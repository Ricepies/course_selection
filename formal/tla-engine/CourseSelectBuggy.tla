---------------------------- MODULE CourseSelectBuggy ----------------------------
\* NEGATIVE CONTROL for CourseSelect.tla.
\*
\* Same striped seat counters, timetable/conflict checks, elective-only quota,
\* and split Check -> Commit transition, but WITHOUT the per-student shard
\* mutex and with two concurrent request slots per student.  Two requests for
\* the same student can both pass Check before either Commit publishes, so
\* TLC must find a real QuotaSafe / ConflictFree / SeatConservation violation.
\* The fixed spec's `studentBusy` guard forbids the second request from being
\* in flight; here the guard is omitted.
\*
\* WAL/recovery/crash are omitted from this focused negative control; the
\* bug is in the in-memory check/commit interleaving.

EXTENDS Naturals, Sequences, FiniteSets, TLC

CONSTANTS
    Students,
    Sections,
    ElectiveSections,
    Stripes,
    Cap,
    Quota,
    Weeks

VARIABLES
    stripeCount,
    held,
    electivesUsed,
    inflight

vars == <<stripeCount, held, electivesUsed, inflight>>

Threads == 1..2
Ops == {"grant", "drop"}
Stages == {"idle", "acquired", "checked", "done"}
Outcomes == {"none", "ok", "already", "quota", "conflict", "soldout", "notenrolled", "granted", "dropped"}

FirstSection == CHOOSE c \in Sections : TRUE
StripeRank(k) == Cardinality({j \in Stripes : j < k})
StripeInitCount(k) ==
    (Cap \div Cardinality(Stripes))
      + (IF StripeRank(k) < (Cap % Cardinality(Stripes)) THEN 1 ELSE 0)
InitialStripes == [sec \in Sections |-> [k \in Stripes |-> StripeInitCount(k)]]
EmptyHeld == [s \in Students |-> {}]
EmptyElectives == [s \in Students |-> 0]
IdleRecord == [op |-> "none", sec |-> FirstSection, stage |-> "idle", outcome |-> "none"]
IdleSlots == [s \in Students |-> [t \in Threads |-> IdleRecord]]

RECURSIVE SumOver(_, _)
SumOver(f, S) ==
    IF S = {} THEN 0
    ELSE LET x == CHOOSE y \in S : TRUE IN f[x] + SumOver(f, S \ {x})
Remaining(sec) == SumOver(stripeCount[sec], Stripes)

SectionDay(sec) == CASE sec = 4 -> 1 [] OTHER -> 0
SectionLo(sec) == CASE sec = 2 -> 2 [] OTHER -> 1
SectionHi(sec) == CASE sec = 2 -> 3 [] OTHER -> 2
SectionMask(sec) == CASE sec = 3 -> 2 [] OTHER -> 1
IsElective(sec) == sec \in ElectiveSections
BitSet(m, w) == ((m \div (2 ^ (w - 1))) % 2) = 1
MasksOverlap(m1, m2) == \E w \in 1..Weeks : BitSet(m1, w) /\ BitSet(m2, w)
SectionConflicts(a, b) ==
    /\ SectionDay(a) = SectionDay(b)
    /\ SectionLo(a) <= SectionHi(b)
    /\ SectionLo(b) <= SectionHi(a)
    /\ MasksOverlap(SectionMask(a), SectionMask(b))
HasConflict(s, sec) == \E h \in held[s] : SectionConflicts(sec, h)

Init ==
    /\ stripeCount = InitialStripes
    /\ held = EmptyHeld
    /\ electivesUsed = EmptyElectives
    /\ inflight = IdleSlots

\* No mutex guard: either slot for the student may acquire while another slot
\* is already in flight.
Acquire(s, t, sec, op) ==
    /\ op \in Ops
    /\ sec \in Sections
    /\ inflight[s][t].stage = "idle"
    /\ inflight' = [inflight EXCEPT ![s][t] =
          [op |-> op, sec |-> sec, stage |-> "acquired", outcome |-> "none"]]
    /\ UNCHANGED <<stripeCount, held, electivesUsed>>

CheckOutcome(s, sec, op) ==
        IF op = "grant" THEN
            IF sec \in held[s] THEN "already"
            ELSE IF IsElective(sec) /\ Quota > 0 /\ electivesUsed[s] >= Quota THEN "quota"
            ELSE IF HasConflict(s, sec) THEN "conflict"
            ELSE "ok"
        ELSE
            IF sec \notin held[s] THEN "notenrolled" ELSE "ok"

Check(s, t) ==
    /\ inflight[s][t].stage = "acquired"
    /\ LET outcome == CheckOutcome(s, inflight[s][t].sec, inflight[s][t].op)
       IN  /\ inflight' = [inflight EXCEPT ![s][t] =
               [op |-> inflight[s][t].op, sec |-> inflight[s][t].sec,
                stage |-> IF outcome = "ok" THEN "checked" ELSE "done",
                outcome |-> outcome]]
           /\ UNCHANGED <<stripeCount, held, electivesUsed>>

CommitGrant(s, t) ==
    /\ inflight[s][t].stage = "checked"
    /\ inflight[s][t].outcome = "ok"
    /\ inflight[s][t].op = "grant"
    /\ LET sec == inflight[s][t].sec
       IN  /\ Remaining(sec) > 0
           /\ \E k \in Stripes :
                /\ stripeCount[sec][k] > 0
                /\ stripeCount' = [stripeCount EXCEPT ![sec][k] = @ - 1]
           /\ held' = [held EXCEPT ![s] = @ \cup {sec}]
           /\ electivesUsed' = [electivesUsed EXCEPT ![s] =
                 @ + (IF IsElective(sec) THEN 1 ELSE 0)]
           /\ inflight' = [inflight EXCEPT ![s][t].stage = "done",
                                             ![s][t].outcome = "granted"]

CommitDrop(s, t) ==
    /\ inflight[s][t].stage = "checked"
    /\ inflight[s][t].outcome = "ok"
    /\ inflight[s][t].op = "drop"
    /\ LET sec == inflight[s][t].sec
           hk == 1 + ((s - 1) % Cardinality(Stripes))
       IN  /\ sec \in held[s]
           /\ stripeCount' = [stripeCount EXCEPT ![sec][hk] = @ + 1]
           /\ held' = [held EXCEPT ![s] = @ \ {sec}]
           /\ electivesUsed' = [electivesUsed EXCEPT ![s] =
                 @ - (IF IsElective(sec) THEN 1 ELSE 0)]
           /\ inflight' = [inflight EXCEPT ![s][t].stage = "done",
                                             ![s][t].outcome = "dropped"]

Commit(s, t) == CommitGrant(s, t) \/ CommitDrop(s, t)

Release(s, t) ==
    /\ inflight[s][t].stage = "done"
    /\ inflight' = [inflight EXCEPT ![s][t] = IdleRecord]
    /\ UNCHANGED <<stripeCount, held, electivesUsed>>

Next ==
    \/ \E s \in Students, t \in Threads, sec \in Sections, op \in Ops :
         Acquire(s, t, sec, op)
    \/ \E s \in Students, t \in Threads : Check(s, t)
    \/ \E s \in Students, t \in Threads : Commit(s, t)
    \/ \E s \in Students, t \in Threads : Release(s, t)

Spec == Init /\ [][Next]_vars

QuotaSafe ==
    \A s \in Students :
        /\ electivesUsed[s] = Cardinality(held[s] \cap ElectiveSections)
        /\ (Quota > 0 => electivesUsed[s] <= Quota)

ConflictFree ==
    \A s \in Students :
        \A a \in held[s], b \in held[s] :
            (a /= b) => ~SectionConflicts(a, b)

SeatConservation ==
    \A sec \in Sections :
        Remaining(sec) + Cardinality({s \in Students : sec \in held[s]}) = Cap

=============================================================================
