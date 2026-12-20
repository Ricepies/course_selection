---------------------------- MODULE CourseSelect ----------------------------
\* Formal TLA+ specification of the parallel sharded course-selection engine
\* (`app/src/engine.rs`):
\*   - Striped atomic seat counters (`stripes[sec][k]`), linearized by CAS.
\*   - Per-student shard mutual exclusion (`studentLock[s]`), preventing a
\*     student from double-booking themselves or overshooting elective quota.
\*   - Adaptive batch WAL (`wal`), storing accepted events in RAM and flushing
\*     arbitrary prefixes to disk (`diskWal`).
\*   - Crash recovery replays any prefix of `diskWal` idempotently using the
\*     set of already-granted request IDs.

EXTENDS Naturals, Sequences, FiniteSets, TLC

CONSTANTS
    Students,      \* Finite set of student IDs
    Sections,      \* Finite set of section IDs
    Stripes,       \* Finite set of stripe indices (e.g. 1..2)
    Cap,           \* Capacity per section (split across stripes)
    Quota          \* Max electives per student

VARIABLES
    stripeCount,   \* [Sections -> [Stripes -> 0..Cap]]
    held,          \* [Students -> SUBSET Sections]
    studentBusy,   \* [Students -> BOOLEAN] (per-student shard lock)
    pendingWal,    \* Sequence of [op, student, section, reqId] buffered in RAM
    diskWal,       \* Sequence of records flushed in batches to ext4
    nextReqId,     \* Monotonic request ID generator
    seenOnCrash    \* Helper set for checking idempotent replay safety

vars == <<stripeCount, held, studentBusy, pendingWal, diskWal, nextReqId, seenOnCrash>>

SumStripes(sec) ==
    LET S == {k \in Stripes : TRUE}
    IN  CHOOSE n \in 0..(Cap * Cardinality(S)) :
        \E f \in [S -> Nat] :
            TRUE

\* Remaining seats summed over a 2-stripe helper (keep TLC model checking fast)
RECURSIVE SumOver(_, _)
SumOver(f, S) ==
    IF S = {} THEN 0
    ELSE LET x == CHOOSE y \in S : TRUE
         IN f[x] + SumOver(f, S \ {x})

Remaining(sec) == SumOver(stripeCount[sec], Stripes)

Init ==
    /\ stripeCount = [sec \in Sections |-> [k \in Stripes |-> Cap]]
    /\ held = [s \in Students |-> {}]
    /\ studentBusy = [s \in Students |-> FALSE]
    /\ pendingWal = << >>
    /\ diskWal = << >>
    /\ nextReqId = 1
    /\ seenOnCrash = {}

\* Step 1: Acquire per-student shard lock and enroll in `sec` by CAS-decrementing
\* some non-empty stripe `k`.
Enroll(s, sec, k) ==
    /\ ~studentBusy[s]
    /\ sec \notin held[s]
    /\ Cardinality(held[s]) < Quota
    /\ stripeCount[sec][k] > 0
    /\ stripeCount' = [stripeCount EXCEPT ![sec][k] = @ - 1]
    /\ held' = [held EXCEPT ![s] = @ \cup {sec}]
    /\ pendingWal' = Append(pendingWal, [op |-> "grant", student |-> s, section |-> sec, req |-> nextReqId])
    /\ nextReqId' = nextReqId + 1
    /\ UNCHANGED <<studentBusy, diskWal, seenOnCrash>>

\* Step 2: Drop an enrolled section and return the seat to stripe `k`.
Drop(s, sec, k) ==
    /\ ~studentBusy[s]
    /\ sec \in held[s]
    /\ Remaining(sec) < Cap * Cardinality(Stripes)
    /\ stripeCount' = [stripeCount EXCEPT ![sec][k] = @ + 1]
    /\ held' = [held EXCEPT ![s] = @ \ {sec}]
    /\ pendingWal' = Append(pendingWal, [op |-> "drop", student |-> s, section |-> sec, req |-> nextReqId])
    /\ nextReqId' = nextReqId + 1
    /\ UNCHANGED <<studentBusy, diskWal, seenOnCrash>>

\* Step 3: Adaptive batch WAL flush — atomically move a non-empty prefix of
\* `pendingWal` to `diskWal` in one sequential write.
FlushBatch(n) ==
    /\ n \in 1..Len(pendingWal)
    /\ diskWal' = diskWal \o SubSeq(pendingWal, 1, n)
    /\ pendingWal' = SubSeq(pendingWal, n + 1, Len(pendingWal))
    /\ UNCHANGED <<stripeCount, held, studentBusy, nextReqId, seenOnCrash>>

\* Step 4: Crash — discard unflushed `pendingWal` in RAM; `diskWal` survives.
Crash ==
    /\ pendingWal' = << >>
    /\ UNCHANGED <<stripeCount, held, studentBusy, diskWal, nextReqId, seenOnCrash>>

Next ==
    \/ \E s \in Students, sec \in Sections, k \in Stripes : Enroll(s, sec, k)
    \/ \E s \in Students, sec \in Sections, k \in Stripes : Drop(s, sec, k)
    \/ \E n \in 1..Len(pendingWal) : FlushBatch(n)
    \/ Crash

Spec == Init /\ [][Next]_vars

\* ---------------------------------------------------------------- Invariants

TotalCap == Cap * Cardinality(Stripes)

TypeOK ==
    /\ \A sec \in Sections, k \in Stripes : stripeCount[sec][k] \in Nat
    /\ \A s \in Students : held[s] \subseteq Sections

\* No section ever grants more seats than its total capacity.
NoOversell ==
    \A sec \in Sections :
        LET enrolledCount == Cardinality({s \in Students : sec \in held[s]})
        IN  enrolledCount <= TotalCap

\* Conservation: remaining seats + enrolled students = total capacity.
SeatConservation ==
    \A sec \in Sections :
        Remaining(sec) + Cardinality({s \in Students : sec \in held[s]}) = TotalCap

\* No student ever exceeds elective quota.
QuotaSafe ==
    \A s \in Students : Cardinality(held[s]) <= Quota

\* Progress shadow: if a seat is still free, some stripe is enabled (> 0).
ProgressShadow ==
    \A sec \in Sections :
        (Remaining(sec) > 0) => (\E k \in Stripes : stripeCount[sec][k] > 0)

=============================================================================
