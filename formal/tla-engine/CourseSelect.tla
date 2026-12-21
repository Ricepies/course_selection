---------------------------- MODULE CourseSelect ----------------------------
\* Formal TLA+ model of the parallel sharded course-selection engine
\* (`app/src/engine.rs`) and its crash-recovery contract.
\*
\* WHAT IS MODELED
\*   - Per-section striped seat counters `stripeCount[sec][k]`. On startup `Cap`
\*     seats are split across `Stripes` as in `StripedSection::new`:
\*     base = Cap \div |Stripes|, remainder = Cap % |Stripes|, and the first
\*     `remainder` stripes (in numeric stripe order) get one extra seat.
\*     Total capacity of a section is therefore `Cap`, NOT `Cap*|Stripes|`.
\*     Granting a seat CAS-decrements one positive stripe (choosing the
\*     student's hint stripe first, then the lowest positive stripe, matching
\*     the hint-driven victim rescan abstraction).  Dropping returns the seat
\*     to the student's hint stripe, as `StripedSection::release` does.
\*   - Per-student shard mutex as an explicit protocol:
\*       Acquire -> Check (policy/dedup) -> Commit (CAS + publish + WAL) ->
\*       Release.  `studentBusy[s]` is held from Acquire through Release, so
\*       no two requests for the same student can be in the critical section
\*       together.  Other students can interleave between Check and Commit
\*       (so a seat can sell out between check and CAS).
\*   - Section timetable metadata: day, inclusive period interval [lo, hi],
\*     and a `Weeks`-bit week mask.  Conflict = same day, overlapping periods,
\*     and non-empty mask intersection.  A section mask must be nonzero and
\*     fit in `Weeks` bits (`ValidWeekMask`).
\*   - Elective-only quota: `electivesUsed[s]` counts only held sections in
\*     `ElectiveSections`; Quota applies to electives only (Quota > 0 in the
\*     shipped model; Quota = 0 is treated as unlimited, as in the app).
\*   - Request IDs from the finite set `1..MaxReqId`.  Accepted requests are
\*     deduplicated by request ID (`seenReq`), including idempotent retries
\*     and stateful dedup during crash replay.  Failed/rejected requests do
\*     not consume a request ID.
\*   - Adaptive batch WAL: `pendingWal` holds unflushed in-order records;
\*     `FlushBatch(n)` atomically moves a non-empty prefix to `diskWal`.
\*     `Crash` discards `pendingWal`; `Recover` resets all in-memory state
\*     (seat stripes, held, electives, locks, in-flight requests, seenReq) to
\*     the clean baseline and atomically replays `diskWal` in order using the
\*     stateful request-ID dedup function `ReplayLog`.
\*   - Fail-closed WAL writer failure: `WalFail` sets `walFailed`; flushing is
\*     disabled and any new or already-checked request is rejected with
\*     outcome "walerror" without mutating state or appending a WAL record.
\*     Likewise, a request that passed Check while the bounded WAL had room
\*     can lose the race to another commit that fills the last slot; its
\*     checked Commit is then rejected fail-closed with "walerror" without
\*     mutation (unless the grant is already sold out, in which case
\*     "soldout" is reported).  Recover (a fresh process) clears the failure
\*     flag.
\*
\* WHAT IS NOT MODELED (documented simplifications)
\*   - GPA gates and per-tag plan authorization are omitted; every section in
\*     `Sections` is assumed authorized and GPA-passing.  `ElectiveSections`
\*     captures the required/elective distinction that affects quota.
\*   - Each section has a single (day, period interval, week mask) meeting
\*     slot; multi-meeting sections and <=64-bit validation beyond `Weeks`
\*     bits are not modeled.
\*   - Actual file I/O, torn writes/checksums, SQLite mirroring, checkpoints,
\*     truncation, and admin updates are not modeled.  WAL appends are modeled
\*     atomically with the in-memory publish (whereas the Rust app appends
\*     after releasing the shard lock); WAL order is the commit order.
\*   - Stripe choice during grant is abstracted as hint-first then lowest
\*     positive stripe rather than a full cyclic victim rescan; total seats
\*     and safety invariants are unaffected.
\*   - Section metadata functions are a fixed table for sections 1..4 (read
\*     from `TLA`-evaluable constants; TLC config files cannot bind record
\*     constants).  Configure `Sections` as a subset of {1,2,3,4}.
\*   - IDs must be positive integers; `Stripes` must be 1..K.
\*   - Liveness/fairness is not proved; ProgressShadow is a safety shadow.
\*   - The SQLite integration / write-only WAL bugs in the current app are
\*     outside this model; this is the intended recovery contract.
\*
\* FINITENESS
\*   All variables have finite domains: `stripeCount` in 0..Cap, `held` finite
\*   subsets, `inflight` finite records, `seenReq` finite map, sequences of
\*   well-formed records bounded by `Len(pendingWal)+Len(diskWal) <= MaxLogLen`
\*   (and naturally by `MaxReqId` because accepted request IDs are unique),
\*   finite phase/error flags.  No VIEW is
\*   used, so WAL and recovery states are explored and checked directly.
\*
\* NEGATIVE CONTROL: `CourseSelectBuggy.tla` drops the per-student lock
\* guard with two concurrent request slots per student; TLC finds a real
\* QuotaSafe/ConflictFree/double-booking violation there.

EXTENDS Naturals, Sequences, FiniteSets, TLC

CONSTANTS
    Students,          \* Finite set of positive-integer student IDs
    Sections,          \* Finite subset of {1,2,3,4}
    ElectiveSections,  \* Subset of Sections whose enrollment consumes quota
    Stripes,           \* Finite set of stripe IDs, must be 1..K
    Cap,               \* Total seats per section, split across stripes
    Quota,             \* Max elective sections per student (0 = unlimited)
    Weeks,             \* Number of week bits in a mask (e.g. 2..64)
    MaxReqId,          \* Request IDs are 1..MaxReqId
    MaxLogLen          \* Bound on Len(pendingWal)+Len(diskWal)

VARIABLES
    stripeCount,       \* [Sections -> [Stripes -> 0..Cap]]
    held,              \* [Students -> SUBSET Sections]
    electivesUsed,     \* [Students -> 0..|Sections|]
    studentBusy,       \* [Students -> BOOLEAN] per-student shard mutex
    inflight,          \* [Students -> request/stage record]
    pendingWal,        \* Sequence of [op, student, section, req] in RAM
    diskWal,           \* Sequence of flushed WAL records (prefix of commits)
    seenReq,           \* [1..MaxReqId -> {"none","grant","drop"}] dedup map
    phase,             \* "normal" | "crashed"
    walFailed          \* Simulated WAL writer failure (fail-closed)

vars == << stripeCount, held, electivesUsed, studentBusy, inflight,
          pendingWal, diskWal, seenReq, phase, walFailed >>

----------------------------------------------------------------------------
\* Derived domains and helpers
----------------------------------------------------------------------------

ReqIds == 1..MaxReqId
NumStripes == Cardinality(Stripes)
Ops == {"grant", "drop"}
Stages == {"idle", "acquired", "checked", "done"}
Outcomes ==
    {"none", "ok", "duplicate", "already", "quota", "conflict",
     "soldout", "notenrolled", "walerror", "granted", "dropped"}
FinalOutcomes == Outcomes \ {"none", "ok"}

FirstSection == CHOOSE c \in Sections : TRUE
FirstStripe == CHOOSE k \in Stripes : TRUE

\* Number of stripes preceding k in numeric order (0-based rank).
StripeRank(k) == Cardinality({j \in Stripes : j < k})

\* Capacity split exactly as app/src/engine.rs StripedSection::new.
StripeBase == Cap \div NumStripes
StripeRem == Cap % NumStripes
StripeInitCount(k) ==
    StripeBase + (IF StripeRank(k) < StripeRem THEN 1 ELSE 0)

InitialStripes ==
    [sec \in Sections |-> [k \in Stripes |-> StripeInitCount(k)]]

EmptyHeld == [s \in Students |-> {}]
EmptyElectives == [s \in Students |-> 0]
EmptyLocks == [s \in Students |-> FALSE]
EmptySeen == [r \in ReqIds |-> "none"]
IdleInflight ==
    [s \in Students |->
        [op |-> "none", sec |-> FirstSection, req |-> 1,
         stage |-> "idle", outcome |-> "none"]]

TotalCap == Cap

\* Total number of accepted WAL records in RAM plus on disk, and whether the
\* bounded log has reached MaxLogLen.
WalLen == Len(pendingWal) + Len(diskWal)
LogFull == WalLen >= MaxLogLen

\* Sum stripe counters without recursion: count (stripe, seat) pairs.
\* Each stripe count lies in 0..Cap, so Cardinality is exactly the sum.
RemainingIn(sc, sec) ==
    Cardinality({ <<k, i>> \in Stripes \X (1..Cap) :
                    i <= sc[sec][k] })

Remaining(sec) == RemainingIn(stripeCount, sec)

\* Fixed timetable metadata table for sections 1..4 (see NOT MODELED above).
\*   1: day 0, periods 1..2, week mask 1 (elective)
\*   2: day 0, periods 2..3, week mask 1 (conflicts with 1)
\*   3: day 0, periods 1..2, week mask 2 (disjoint week mask from 1 and 2)
\*   4: day 1, periods 1..2, week mask 1 (different day)
SectionDay(sec) == CASE sec = 4 -> 1 [] OTHER -> 0
SectionLo(sec) == CASE sec = 2 -> 2 [] OTHER -> 1
SectionHi(sec) == CASE sec = 2 -> 3 [] OTHER -> 2
SectionMask(sec) == CASE sec = 3 -> 2 [] OTHER -> 1

IsElective(sec) == sec \in ElectiveSections

BitSet(m, w) == ((m \div (2 ^ (w - 1))) % 2) = 1
ValidWeekMask(m) == m \in 1..((2 ^ Weeks) - 1)
MasksOverlap(m1, m2) ==
    \E w \in 1..Weeks : BitSet(m1, w) /\ BitSet(m2, w)

SectionConflicts(a, b) ==
    /\ SectionDay(a) = SectionDay(b)
    /\ SectionLo(a) <= SectionHi(b)
    /\ SectionLo(b) <= SectionHi(a)
    /\ MasksOverlap(SectionMask(a), SectionMask(b))

HasConflict(s, sec) ==
    \E h \in held[s] : SectionConflicts(sec, h)

\* Student hint stripe: the app computes the 0-based stripe index as
\* `student_id % stripes_len` (positive integer student IDs).  Mapping index
\* h in 0..NumStripes-1 to the 1-based stripe ID h+1 gives:
HintStripe(s) == 1 + (s % NumStripes)

\* Deterministic abstraction of try_acquire's hint + victim rescan: try the
\* hint stripe, else pick the lowest positive stripe.  Only called when
\* Remaining(sec) > 0.
PickStripeIn(sc, sec, s) ==
    IF sc[sec][HintStripe(s)] > 0
    THEN HintStripe(s)
    ELSE LET Pos == {k \in Stripes : sc[sec][k] > 0}
         IN  IF Pos = {}
             THEN HintStripe(s)
             ELSE CHOOSE k \in Pos : \A j \in Pos : k <= j

PickStripe(sec, s) == PickStripeIn(stripeCount, sec, s)

RecWellFormed(rec) ==
    /\ rec.op \in Ops
    /\ rec.student \in Students
    /\ rec.section \in Sections
    /\ rec.req \in ReqIds

----------------------------------------------------------------------------
\* Initial state
----------------------------------------------------------------------------

\* Model configuration sanity: the spec's derivations assume these.
ConfigWellFormed ==
    /\ Students /= {}
    /\ Sections /= {}
    /\ Sections \subseteq 1..4
    /\ ElectiveSections \subseteq Sections
    /\ Stripes = 1..NumStripes
    /\ Cap >= 0
    /\ Quota >= 0
    /\ Weeks >= 1
    /\ MaxReqId >= 1
    /\ MaxLogLen >= 0
    /\ \A s \in Students : s >= 1

ASSUME ConfigWellFormed

Init ==
    /\ stripeCount = InitialStripes
    /\ held = EmptyHeld
    /\ electivesUsed = EmptyElectives
    /\ studentBusy = EmptyLocks
    /\ inflight = IdleInflight
    /\ pendingWal = <<>>
    /\ diskWal = <<>>
    /\ seenReq = EmptySeen
    /\ phase = "normal"
    /\ walFailed = FALSE

----------------------------------------------------------------------------
\* Per-student mutex protocol
----------------------------------------------------------------------------

\* Acquire the per-student shard mutex and latch the request parameters.
\* Only one request may be in flight per student.  Request IDs of concurrent
\* in-flight requests are distinct; retries of an already-seen reqId are
\* allowed and will be reported as "duplicate" by Check.
Acquire(s, sec, req, op) ==
    /\ phase = "normal"
    /\ ~studentBusy[s]
    /\ inflight[s].stage = "idle"
    /\ op \in Ops
    /\ sec \in Sections
    /\ req \in ReqIds
    /\ \A t \in Students :
         ~(studentBusy[t] /\ inflight[t].req = req)
    /\ studentBusy' = [studentBusy EXCEPT ![s] = TRUE]
    /\ inflight' = [inflight EXCEPT ![s] =
          [op |-> op, sec |-> sec, req |-> req,
           stage |-> "acquired", outcome |-> "none"]]
    /\ UNCHANGED <<stripeCount, held, electivesUsed, pendingWal,
                   diskWal, seenReq, phase, walFailed>>

\* Policy decision under the shard lock.  This step reads in-memory state and
\* records a decision; it does not mutate shared seats or enrollment state.
\* The separate Check/Commit split is what exposes the same-student race in
\* the negative control when the lock is omitted.
CheckOutcome(s, sec, req, op) ==
        IF seenReq[req] /= "none" THEN "duplicate"
        ELSE IF walFailed THEN "walerror"
        ELSE IF LogFull THEN "walerror"
        ELSE IF op = "grant" THEN
            IF sec \in held[s] THEN "already"
            ELSE IF IsElective(sec) /\ Quota > 0 /\ electivesUsed[s] >= Quota
                THEN "quota"
            ELSE IF HasConflict(s, sec) THEN "conflict"
            ELSE "ok"
        ELSE
            IF sec \notin held[s] THEN "notenrolled"
            ELSE "ok"

Check(s) ==
    /\ phase = "normal"
    /\ studentBusy[s]
    /\ inflight[s].stage = "acquired"
    /\ LET outcome ==
           CheckOutcome(s, inflight[s].sec, inflight[s].req, inflight[s].op)
       IN  /\ inflight' = [inflight EXCEPT ![s] =
                [op |-> inflight[s].op,
                 sec |-> inflight[s].sec,
                 req |-> inflight[s].req,
                 stage |-> IF outcome = "ok" THEN "checked" ELSE "done",
                 outcome |-> outcome]]
           /\ UNCHANGED <<stripeCount, held, electivesUsed, studentBusy,
                          pendingWal, diskWal, seenReq, phase,
                          walFailed>>

\* Commit a checked grant: CAS-decrement a positive stripe, publish held/
\* electivesUsed, buffer WAL record, and mark request ID seen.
CommitGrantOk(s) ==
    /\ phase = "normal"
    /\ ~walFailed
    /\ studentBusy[s]
    /\ inflight[s].stage = "checked"
    /\ inflight[s].outcome = "ok"
    /\ inflight[s].op = "grant"
    /\ WalLen < MaxLogLen
    /\ LET sec == inflight[s].sec
           req == inflight[s].req
           rec == [op |-> "grant", student |-> s,
                   section |-> sec, req |-> req]
       IN  /\ Remaining(sec) > 0
           /\ LET k == PickStripe(sec, s)
              IN  /\ stripeCount' =
                      [stripeCount EXCEPT ![sec][k] = @ - 1]
                  /\ held' = [held EXCEPT ![s] = @ \cup {sec}]
                  /\ electivesUsed' =
                      [electivesUsed EXCEPT ![s] =
                         @ + (IF IsElective(sec) THEN 1 ELSE 0)]
                  /\ pendingWal' = Append(pendingWal, rec)
                  /\ seenReq' = [seenReq EXCEPT ![req] = "grant"]
                  /\ inflight' = [inflight EXCEPT ![s].stage = "done",
                                                    ![s].outcome = "granted"]
                  /\ UNCHANGED <<studentBusy, diskWal, phase,
                                 walFailed>>

\* CAS failed: another student took the last seat after Check passed.
CommitGrantSoldOut(s) ==
    /\ phase = "normal"
    /\ ~walFailed
    /\ studentBusy[s]
    /\ inflight[s].stage = "checked"
    /\ inflight[s].outcome = "ok"
    /\ inflight[s].op = "grant"
    /\ LET sec == inflight[s].sec IN Remaining(sec) = 0
    /\ inflight' = [inflight EXCEPT ![s].stage = "done",
                                      ![s].outcome = "soldout"]
    /\ UNCHANGED <<stripeCount, held, electivesUsed, studentBusy,
                   pendingWal, diskWal, seenReq, phase, walFailed>>

\* Commit a checked drop: return seat to the student's hint stripe, remove
\* held section, decrement elective counter if elective, append WAL, dedup.
CommitDrop(s) ==
    /\ phase = "normal"
    /\ ~walFailed
    /\ studentBusy[s]
    /\ inflight[s].stage = "checked"
    /\ inflight[s].outcome = "ok"
    /\ inflight[s].op = "drop"
    /\ WalLen < MaxLogLen
    /\ LET sec == inflight[s].sec
           req == inflight[s].req
           rec == [op |-> "drop", student |-> s,
                   section |-> sec, req |-> req]
           hk == HintStripe(s)
       IN  /\ sec \in held[s]
           /\ (IsElective(sec) => electivesUsed[s] > 0)
           /\ stripeCount' =
                  [stripeCount EXCEPT ![sec][hk] = @ + 1]
              /\ held' = [held EXCEPT ![s] = @ \ {sec}]
              /\ electivesUsed' =
                  [electivesUsed EXCEPT ![s] =
                     @ - (IF IsElective(sec) THEN 1 ELSE 0)]
              /\ pendingWal' = Append(pendingWal, rec)
              /\ seenReq' = [seenReq EXCEPT ![req] = "drop"]
              /\ inflight' = [inflight EXCEPT ![s].stage = "done",
                                                ![s].outcome = "dropped"]
              /\ UNCHANGED <<studentBusy, diskWal, phase, walFailed>>

\* A checked request whose bounded WAL filled up after Check passed (another
\* student's commit took the last slot).  Reject it fail-closed with
\* "walerror" without mutating enrollment state or appending a WAL record.
\* A checked grant whose section is sold out is handled by
\* CommitGrantSoldOut instead (sold-out takes precedence over log-full).
CommitLogFull(s) ==
    /\ phase = "normal"
    /\ ~walFailed
    /\ studentBusy[s]
    /\ inflight[s].stage = "checked"
    /\ inflight[s].outcome = "ok"
    /\ LogFull
    /\ (inflight[s].op = "drop" \/ Remaining(inflight[s].sec) > 0)
    /\ inflight' = [inflight EXCEPT ![s].stage = "done",
                                      ![s].outcome = "walerror"]
    /\ UNCHANGED <<stripeCount, held, electivesUsed, studentBusy,
                   pendingWal, diskWal, seenReq, phase, walFailed>>

\* A checked request when the WAL writer is failed is rejected closed
\* without mutating enrollment state or writing a WAL record.
CommitWalFailed(s) ==
    /\ phase = "normal"
    /\ walFailed
    /\ studentBusy[s]
    /\ inflight[s].stage = "checked"
    /\ inflight' = [inflight EXCEPT ![s].stage = "done",
                                      ![s].outcome = "walerror"]
    /\ UNCHANGED <<stripeCount, held, electivesUsed, studentBusy,
                   pendingWal, diskWal, seenReq, phase, walFailed>>

Commit(s) ==
    \/ CommitGrantOk(s)
    \/ CommitGrantSoldOut(s)
    \/ CommitDrop(s)
    \/ CommitLogFull(s)
    \/ CommitWalFailed(s)

\* Release the per-student shard mutex.
Release(s) ==
    /\ phase = "normal"
    /\ studentBusy[s]
    /\ inflight[s].stage = "done"
    /\ studentBusy' = [studentBusy EXCEPT ![s] = FALSE]
    /\ inflight' = [inflight EXCEPT ![s] = IdleInflight[s]]
    /\ UNCHANGED <<stripeCount, held, electivesUsed, pendingWal,
                   diskWal, seenReq, phase, walFailed>>

----------------------------------------------------------------------------
\* Reference replay used by the recovery-consistency invariant
----------------------------------------------------------------------------

RECURSIVE ReplayAux(_, _, _, _, _, _)
ReplayAux(sc, hs, eu, sn, i, log) ==
    IF i > Len(log)
    THEN [stripeCount |-> sc, held |-> hs,
          electivesUsed |-> eu, seenReq |-> sn]
    ELSE LET rec == log[i]
         IN  IF sn[rec.req] /= "none"
             THEN ReplayAux(sc, hs, eu, sn, i + 1, log)
             ELSE IF rec.op = "grant"
             THEN LET k == PickStripeIn(sc, rec.section, rec.student)
                      sc2 == [sc EXCEPT ![rec.section][k] = @ - 1]
                      hs2 == [hs EXCEPT ![rec.student] =
                                     @ \cup {rec.section}]
                      eu2 == [eu EXCEPT ![rec.student] =
                                     @ + (IF IsElective(rec.section)
                                          THEN 1 ELSE 0)]
                      sn2 == [sn EXCEPT ![rec.req] = "grant"]
                  IN  ReplayAux(sc2, hs2, eu2, sn2, i + 1, log)
             ELSE LET hk == HintStripe(rec.student)
                      sc2 == [sc EXCEPT ![rec.section][hk] = @ + 1]
                      hs2 == [hs EXCEPT ![rec.student] =
                                     @ \ {rec.section}]
                      eu2 == [eu EXCEPT ![rec.student] =
                                     @ - (IF IsElective(rec.section)
                                          THEN 1 ELSE 0)]
                      sn2 == [sn EXCEPT ![rec.req] = "drop"]
                  IN  ReplayAux(sc2, hs2, eu2, sn2, i + 1, log)

ReplayLog(log) ==
    ReplayAux(InitialStripes, EmptyHeld, EmptyElectives, EmptySeen, 1, log)

----------------------------------------------------------------------------
\* WAL flush, writer failure, crash and recovery
----------------------------------------------------------------------------

\* Adaptive batch flush: atomically move a non-empty prefix to diskWal.
FlushBatch(n) ==
    /\ phase = "normal"
    /\ ~walFailed
    /\ n \in 1..Len(pendingWal)
    /\ diskWal' = diskWal \o SubSeq(pendingWal, 1, n)
    /\ pendingWal' = SubSeq(pendingWal, n + 1, Len(pendingWal))
    /\ UNCHANGED <<stripeCount, held, electivesUsed, studentBusy, inflight,
                   seenReq, phase, walFailed>>

\* Simulated WAL writer/sync failure.  All subsequent mutating commits are
\* rejected fail-closed until a fresh process recovers.
WalFail ==
    /\ phase = "normal"
    /\ ~walFailed
    /\ walFailed' = TRUE
    /\ UNCHANGED <<stripeCount, held, electivesUsed, studentBusy, inflight,
                   pendingWal, diskWal, seenReq, phase>>

\* Crash: RAM (pendingWal and stale in-memory state) is lost; diskWal survives.
\* In-memory state is left stale until Recover runs.
Crash ==
    /\ phase = "normal"
    /\ phase' = "crashed"
    /\ pendingWal' = <<>>
    /\ UNCHANGED <<stripeCount, held, electivesUsed, studentBusy, inflight,
                   diskWal, seenReq, walFailed>>

\* Recovery: reset all in-memory state from the clean baseline and replay
\* diskWal in order with stateful request-ID dedup (ReplayLog skips any
\* request ID already applied earlier in the log).  A fresh process clears a
\* previous WAL writer failure.
Recover ==
    /\ phase = "crashed"
    /\ LET R == ReplayLog(diskWal)
       IN  /\ stripeCount' = R.stripeCount
           /\ held' = R.held
           /\ electivesUsed' = R.electivesUsed
           /\ seenReq' = R.seenReq
    /\ studentBusy' = EmptyLocks
    /\ inflight' = IdleInflight
    /\ pendingWal' = <<>>
    /\ phase' = "normal"
    /\ walFailed' = FALSE
    /\ UNCHANGED <<diskWal>>

Next ==
    \/ \E s \in Students, sec \in Sections, r \in ReqIds, op \in Ops :
         Acquire(s, sec, r, op)
    \/ \E s \in Students : Check(s)
    \/ \E s \in Students : Commit(s)
    \/ \E s \in Students : Release(s)
    \/ \E n \in 1..Len(pendingWal) : FlushBatch(n)
    \/ WalFail
    \/ Crash
    \/ Recover

Spec == Init /\ [][Next]_vars

----------------------------------------------------------------------------
\* Invariants
----------------------------------------------------------------------------

TypeOK ==
    /\ \A sec \in Sections, k \in Stripes :
         stripeCount[sec][k] \in 0..Cap
    /\ \A s \in Students : held[s] \subseteq Sections
    /\ \A s \in Students : electivesUsed[s] \in 0..Cardinality(Sections)
    /\ \A s \in Students : studentBusy[s] \in BOOLEAN
    /\ \A s \in Students :
         /\ inflight[s].op \in Ops \cup {"none"}
         /\ inflight[s].sec \in Sections
         /\ inflight[s].req \in ReqIds
         /\ inflight[s].stage \in Stages
         /\ inflight[s].outcome \in Outcomes
    /\ phase \in {"normal", "crashed"}
    /\ walFailed \in BOOLEAN
    /\ \A r \in ReqIds : seenReq[r] \in {"none", "grant", "drop"}
    /\ \A i \in 1..Len(pendingWal) : RecWellFormed(pendingWal[i])
    /\ \A i \in 1..Len(diskWal) : RecWellFormed(diskWal[i])
    /\ NumStripes > 0
    /\ \A sec \in Sections :
         /\ SectionDay(sec) \in 0..6
         /\ 1 <= SectionLo(sec)
         /\ SectionLo(sec) <= SectionHi(sec)
         /\ SectionHi(sec) <= 12
         /\ ValidWeekMask(SectionMask(sec))

\* Cap is total per section; stripes hold a split of Cap (base + remainder).

\* The shard mutex is held exactly while a request is in flight, and the
\* (stage, outcome) pairing is one the protocol can actually produce.
StageLockConsistent ==
    \A s \in Students :
        /\ studentBusy[s] <=> (inflight[s].stage /= "idle")
        /\ (inflight[s].stage = "idle"
                => inflight[s] = IdleInflight[s])
        /\ (inflight[s].stage = "acquired"
                => inflight[s].outcome = "none" /\ inflight[s].op \in Ops)
        /\ (inflight[s].stage = "checked"
                => inflight[s].outcome = "ok" /\ inflight[s].op \in Ops)
        /\ (inflight[s].stage = "done"
                => inflight[s].outcome \in FinalOutcomes)

\* Concurrent in-flight requests from different students never share a
\* request ID (Acquire's uniqueness guard).
RequestIdUniqueInFlight ==
    \A s, t \in Students :
        (s /= t /\ studentBusy[s] /\ studentBusy[t])
            => inflight[s].req /= inflight[t].req

\* A request in flight is not stuck: at every stage in the normal phase, at
\* least one protocol step for that student is actually enabled.  In
\* particular, a "checked" request must have some Commit branch applicable
\* (including the WAL-full fail-closed branch).
NoStuckInflight ==
    /\ StageLockConsistent
    /\ (phase = "normal" =>
          \A s \in Students :
              /\ (inflight[s].stage = "acquired" => ENABLED(Check(s)))
              /\ (inflight[s].stage = "checked" => ENABLED(Commit(s)))
              /\ (inflight[s].stage = "done" => ENABLED(Release(s))))

NoOversell ==
    \A sec \in Sections :
        Cardinality({s \in Students : sec \in held[s]}) <= Cap

SeatConservation ==
    \A sec \in Sections :
        Remaining(sec) + Cardinality({s \in Students : sec \in held[s]})
            = Cap

QuotaSafe ==
    \A s \in Students :
        /\ electivesUsed[s] =
             Cardinality(held[s] \cap ElectiveSections)
        /\ (Quota > 0 => electivesUsed[s] <= Quota)

ConflictFree ==
    \A s \in Students :
        \A a \in held[s], b \in held[s] :
            (a /= b) => ~SectionConflicts(a, b)

ProgressShadow ==
    \A sec \in Sections :
        /\ Remaining(sec) \in 0..Cap
        /\ (Remaining(sec) > 0)
             <=> (\E k \in Stripes : stripeCount[sec][k] > 0)
        /\ (Remaining(sec) = 0)
             => (\A k \in Stripes : stripeCount[sec][k] = 0)

WalWellFormed ==
    /\ \A i \in 1..Len(pendingWal) : RecWellFormed(pendingWal[i])
    /\ \A i \in 1..Len(diskWal) : RecWellFormed(diskWal[i])

WalUnique ==
    /\ \A i, j \in 1..Len(pendingWal) :
         (i /= j) => pendingWal[i].req /= pendingWal[j].req
    /\ \A i, j \in 1..Len(diskWal) :
         (i /= j) => diskWal[i].req /= diskWal[j].req
    /\ \A i \in 1..Len(pendingWal), j \in 1..Len(diskWal) :
         pendingWal[i].req /= diskWal[j].req

WalBounded ==
    Len(pendingWal) + Len(diskWal) <= MaxLogLen

\* The live in-memory state equals replaying the durable log followed by the
\* unflushed suffix; after Recover (pendingWal = <<>>) it equals ReplayLog of
\* diskWal.  This checks both idempotent replay and recovery consistency,
\* including seat counts, held sets, electivesUsed and the dedup map.
ReplayConsistency ==
    /\ phase = "normal" =>
         LET R == ReplayLog(diskWal \o pendingWal)
         IN  /\ stripeCount = R.stripeCount
             /\ held = R.held
             /\ electivesUsed = R.electivesUsed
             /\ seenReq = R.seenReq
    /\ phase = "crashed" =>
         \* Stale RAM is allowed, but the pending RAM WAL must have been
         \* dropped; recovery will rebuild exactly ReplayLog(diskWal).
         pendingWal = <<>>

=============================================================================
