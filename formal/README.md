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

Two kernels for the allocator and two for the temporal logic is deliberate:
a single checker accepting a proof cannot distinguish "the theorem is true"
from "this checker has a bug or I mis-stated the theorem". Independent
agreement across Lean, Rocq, and Agda is much stronger evidence.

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

- **No refinement from Rust to the Lean model.** The proofs concern an abstract
  model. That the Rust in `../impl/` implements that model is established by
  review and tests, not by proof. Verus or Iris would close this gap.
- **No liveness / lock-freedom.** `progress` is the safety shadow: a free seat
  implies *some* stripe is enabled. It is not a fairness-aware progress theorem.
- **No performance claim.** Striping and group commit are measured
  (`../impl/`), not proved.
- **Bounded model checks are bounded.** Z3 explores K=3 stripes, C=2 seats,
  12 steps. That is a bug-finding tool, not a proof for all parameters; the
  unbounded statement is the Lean/Rocq theorem.
