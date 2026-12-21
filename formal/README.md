# Course Selection System — Formal Development

This directory contains machine-checked proofs for the course-selection design in
`../design/DESIGN.md`. Everything here re-checks from scratch with:

```bash
./verify_all.sh
```

## Why these particular theorems

The design makes three claims that are easy to get subtly wrong, so each is
proved rather than asserted:

1. **The seat counter never oversells.** A striped atomic counter is the
   hot path; if striping or the CAS loop is wrong, seats are handed out twice.
2. **The week-mask optimisation preserves meaning.** Replacing a week-pattern
   predicate with a single `u64` AND is a real optimisation with real bug
   potential (off-by-one on week 1 vs bit 0).
3. **A crash cannot oversell.** Disk I/O is off the decision path, so a request
   can be acked before it is durable. That is only safe if replaying a
   truncated log still respects capacity.

## What is where

| Path | Tool | Proves |
|---|---|---|
| `lean-allocator/SeatAlloc.lean` | Lean 4.36 | seat invariant, no-oversell, progress, striped refines counter |
| `lean-temporal/Temporal.lean` | Lean 4.36 | mask ⟺ semantic weeks, conflict symmetry, incremental check |
| `lean-recovery/Recovery.lean` | Lean 4.36 | replay safety, crash-at-prefix, checkpointing, request idempotency |
| `rocq-allocator/Alloc.v` | Rocq 9.3 | the allocator invariants again, in a **different kernel** |
| `agda-temporal/Temporal.agda` | Agda 2.8 | the temporal semantics again, **dependently typed** |
| `z3-bmc/*.smt2` | Z3 4.16 | concurrency: no interleaving oversells; the buggy variant does |
| `tla-engine/CourseSelect.tla` | TLC (tla2tools 1.8.0) | finite-state model check of the parallel engine design: striped seats, per-student sharding, batch WAL, and safety invariants |

Two kernels for the allocator and two for the temporal logic is deliberate:
a single checker accepting a proof cannot distinguish "the theorem is true"
from "this checker has a bug or I mis-stated the theorem". Independent
agreement across Lean, Rocq, and Agda is much stronger evidence.

## TLA+ engine model (TLC)

`tla-engine/` contains an explicit-state TLA+ model of the parallel engine
(`CourseSelect.tla` + `CourseSelect.cfg`). TLC exhaustively explores the
reachable states of the model under the finite constants and bounds in the
config/specification and checks every `INVARIANT` listed there — for the
shipped config, the no-oversell, seat-conservation, quota, type, and progress
shadow invariants — plus any deadlock. If extra negative-control configs
(`*buggy*`, `*bad*`, `*negative*`, `*broken*`, or `*control*` `.cfg` files)
are present next to the default spec, the wrapper runs them too and requires
each to produce a real violation, so a green run is evidence the model can
express failures rather than that the invariant is vacuous.

TLC is a bounded model checker, not a theorem prover. A successful run proves
the invariants for **that finite instance and whatever bounds are encoded in
the spec** (for example the small constant sets in `CourseSelect.cfg` and any
bounded counters/sequences or `VIEW` projection), not for arbitrary numbers of
students, sections, stripes, capacities, or unbounded WAL lengths. If the spec
leaves state unbounded, TLC will not terminate; the wrapper reports that as a
timeout failure. The unbounded safety arguments remain the Lean/Rocq proofs
above.

Run it through the unified script (step 7) or directly:

```bash
./tla-engine/run_tlc.sh                         # CourseSelect.tla + .cfg
./tla-engine/run_tlc.sh MySpec.tla [MySpec.cfg] # explicit spec/config
TLC_TIMEOUT=300 ./tla-engine/run_tlc.sh         # per-run timeout (s), default 120
TLA2TOOLS_JAR=/path/to/tla2tools.jar ./tla-engine/run_tlc.sh
TLC_RUN_NEGATIVE=0 ./tla-engine/run_tlc.sh      # skip negative controls
```

Requirements: a Java runtime (tested with Java 27) and `tla2tools.jar`
v1.8.0. The jar is not committed; `run_tlc.sh` looks in `$TLA2TOOLS_JAR`,
`tla-engine/tla2tools.jar`, then `~/.cache/tla2tools/tla2tools.jar`
(respecting `XDG_CACHE_HOME`). If missing, it downloads the jar from the TLA+
GitHub release, falling back to the GitHub API asset endpoint, verifies it,
and caches it. Once cached (or pointed to by `TLA2TOOLS_JAR`), the script runs
fully offline. TLC runs in a temporary directory, so `states/` and trace files
never pollute the repository. The wrapper exits non-zero on timeout, solver
error, or invariant violation.

## Axiom footprints

Every Lean theorem was checked with `#print axioms`. All depend only on Lean's
three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) or fewer.
**No `sorry`, no `sorryAx`, no custom axioms.** Rocq reports every key theorem
as *"Closed under the global context"* — the strongest possible statement, i.e.
no assumptions at all.

## The model checker has teeth

An `unsat` from a bounded model check is worthless if the encoding cannot
express a bug. So every Z3 file carries **negative controls**:

- `alloc_safe.smt2` is `unsat` for oversell, *and* `sat` for "can an
  oversold state be expressed at all".
- `alloc_buggy.smt2` models the same system with a **non-atomic**
  read-modify-write and must return `sat` with a counterexample. It does:
  the lost-update race drives the count to −1.
- `double_book.smt2` is `unsat` for double-booking *with* the per-student
  guard and `sat` *without* it.

That contrast is the evidence. Without it, `unsat` only proves the constraints
were contradictory.

## A specification bug found during the work

The recovery agent was asked to prove `dedup_idempotent`:
`replay (dedup log) s0 = replay log s0`.

**That statement is false**, and the file proves its negation with a concrete
two-event witness (`dedup_not_replay_preserving`). The reason: `dedup` filters
the *log*, but replay's grant decision is a fold over that log, so filtering
removes a grant rather than preventing a double-charge. Idempotency has to be
stateful — the replay step must consult a table of already-granted request ids.

The corrected development (§9 of `Recovery.lean`) does exactly that and proves
`replayD_dedup_eq` and `replayD_retry_noop` against the stateful version. This
is recorded rather than quietly deleted because it is the kind of error the
formalisation exists to catch: the original claim looked obviously true.

## What is NOT proved

- **No refinement from Rust to the Lean/TLA+ model.** The proofs concern an
  abstract model. That the Rust in `../impl/` (or the engine in `../app/`)
  implements that model is established by review and tests, not by proof.
  Verus or Iris would close this gap.
- **No liveness / lock-freedom.** `progress` is the safety shadow: a free seat
  implies *some* stripe is enabled. It is not a fairness-aware progress theorem,
  and TLC only checks liveness properties if the config explicitly lists
  `PROPERTIES` (the shipped config checks safety invariants, not fairness).
- **No performance claim.** Striping and group commit are measured
  (`../impl/`), not proved.
- **Bounded model checks are bounded.** Z3 explores K=3 stripes, C=2 seats,
  12 steps. TLC checks only the finite constants/bounds in the selected
  `.cfg`/spec; it is exhaustive for that finite model, but not a proof for all
  parameters or unbounded sequences. Both are bug-finding/sanity checks; the
  unbounded safety statement is the Lean/Rocq theorem.
