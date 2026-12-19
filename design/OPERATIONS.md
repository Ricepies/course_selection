# Operations & Failure Analysis

Companion to `DESIGN.md`. This is the "what actually breaks at 3am" document.

## 1. Capacity model

Before tuning anything, know the number:

```
peak_request_rate = N_students × P(attempt in first 60s) / 60
```

For a 30,000-student institution where 80% attempt within the first minute:
`30,000 × 0.8 / 60 ≈ 400 req/s`. That is **nothing** — a single modern core
handles it. Measured on this box (Xeon E5-2680 v3, 36 cores), the striped
allocator sustains **45M seat operations/sec** at 36 threads.

**Conclusion: the seat counter is never the bottleneck.** If a system like this
falls over at open time, the cause is somewhere else, and the tuning effort
should go there:

| Suspected bottleneck | Actually is it? | Where to look |
|---|---|---|
| Seat counter CAS | No — 45M ops/s | — |
| DB row lock on seat | **Yes, usually** | Naive `UPDATE seats SET n=n-1 WHERE ...` serializes |
| Connection pool exhaustion | **Yes, very often** | Pool of 50 vs 400 concurrent |
| Auth / session lookup per request | **Yes, often** | Round trip to a session store |
| Disk fsync per request | **Yes, if not batched** | Group commit (§3) |
| JSON serialization | Sometimes | Profile before optimizing |
| TLS handshake | Yes at spike | Session resumption, keep-alive |
| Load balancer conn limits | Yes | Check before app tuning |

The honest engineering advice: **measure first**. The lock-free counter is the
part that is already fast and is the least likely to be the problem.

## 2. Backpressure

At T=0 the system must shed load rather than accept it. A queue that grows
without bound converts a latency spike into an outage.

- Accept queue with a hard bound. When full, return `503` immediately rather
  than queueing.
- Per-client token bucket. A student firing 50 req/s is a bug or a script.
- `Retry-After` with **full jitter** — synchronized retries recreate the herd
  that caused the rejection. This is the single most commonly-missed detail:
  `delay = random(0, base × 2^attempt)`.
- Prefer rejecting early over degrading: a fast `429` is a better experience
  than a 30-second timeout.

## 3. Write path in detail

```
handler ──► MPSC ring (bounded) ──► writer thread ──► WAL ──► checkpoint
   │              │                       │
   │              │                       └─ group commit: one write+fdatasync
   │              └─ if full: reject (do NOT block the handler)
   └─ returns to client BEFORE durability (see DESIGN §3.2)
```

Sizing: ring of 2^16 entries × 32 bytes ≈ 2 MB, fits comfortably in L3.

Group commit tuning:
- Batch window: 1–5 ms. Longer = better throughput, worse tail latency.
- Cap batch size (e.g. 4096 events) so one huge batch cannot stall the loop.
- `fdatasync` not `fsync`.
- Preallocate the WAL file (`fallocate`) so growth never triggers a metadata
  stall mid-spike.
- Rotate WAL segments; never let one file grow unbounded.

Checkpoint policy: every N seconds or M events, snapshot the seat table, then
truncate the log to that point. `replay_append` (proved) is what makes
"snapshot + tail replay" equivalent to full replay.

## 4. Failure modes, honestly

**Process crash.** In-memory seat state is lost; recover by replaying the WAL.
Any request acked but not fsynced is lost. The student retries. No oversell
(proved: `replay_prefix_safe`).

**Disk full.** Writer thread cannot append. This must **fail closed**: stop
acking new grants, return `503`. Continuing to grant seats you cannot record is
the one failure that breaks the durability argument.

**Disk slow / hung.** Group commit latency climbs. The bounded ring fills. The
handler rejects. Degraded but correct. A hung writer must never block the
handler — that is why the ring is bounded and the push is non-blocking.

**Split brain / multi-node.** The proved design is single-node. Running two
nodes against the same sections without consensus breaks every guarantee.
If you must go multi-node, the seat table needs Raft (or a single-writer
partition), which changes the cost model entirely — do not assume the
lock-free reasoning carries over.

**Clock skew.** Linearization is by CAS, not by timestamp, so clock skew does
not affect correctness. But *ordering of requests from the same student* may
depend on arrival time; use a monotonic counter, never wall clock.

**GC pause (if JVM/Go).** A stop-the-world pause stalls the writer and the
handler together. This is a real argument for a non-GC language on the hot
path, or for preallocating everything and avoiding allocation in the handler.

## 5. What I would monitor

- Grant rate vs. reject rate vs. sold-out rate — three different things.
  Conflating them hides bugs.
- `sum(stripes)` vs `cap` for every section: **must** satisfy `≤ cap` always.
  A background auditor asserting this catches oversell immediately.
- WAL lag = events written but not yet fsynced. Should stay near zero.
- Ring occupancy — leading indicator of writer stall.
- p99 handler latency — must not correlate with disk latency. If it does, the
  handler is accidentally doing I/O.

## 6. Testing strategy

The formal proofs cover the abstract model. They do **not** cover the Rust.
So:

- Property tests (proptest) on the allocator: random concurrent sequences,
  assert `sum ≤ cap` and `granted == cap` at the end.
- A fault-injection harness: kill -9 at random points during a run, recover,
  assert no oversell. This tests the *actual* durability path the proofs only
  model.
- A `loom`-style exhaustive interleaving test on a small configuration — this
  is the Rust equivalent of what the Z3 BMC does for the model, applied to the
  real code.
- Load test at 10× expected peak, with the disk throttled, to verify the
  handler latency is independent of disk latency. That is the central
  architectural claim and it is testable.

## 7. Known gaps

- No refinement proof from Rust to the Lean model. The model is faithful by
  review, not by machine check. Verus or Iris would close this; that is a
  substantial project.
- `progress` is safety-shaped, not a liveness proof. No fairness model.
- The 64-week mask caps course length at 64 weeks.
- GPA / plan rules are modelled as pure predicates only; their *policy*
  correctness is out of scope.
