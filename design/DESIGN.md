# Course Selection System — Design

## 0. The real problem

You described a "flash sale". That framing is slightly wrong in a way that matters.

A flash sale has *independent* items: my purchase of a shoe does not affect whether you can buy a shirt. Course selection has **coupled constraints**:

- A seat is scarce per (section), and sections are scarce per student.
- A student cannot take two sections that meet at the same time.
- A student must satisfy a fixed plan (required courses, specific tutors).
- A student must reach an elective quota, subject to GPA rules.
- Retries and duplicate submissions must not double-charge a seat.

So the hard part is not decrementing a counter fast. It is **deciding a request against a set of constraints that involve state the request itself is mutating**, in a total order, without letting a slow disk stall the decision.

Three separate problems, easy to conflate:

1. **Mutual exclusion** on a seat — solved by atomic CAS, lock-free, cache-line friendly.
2. **Serializability per student** — a student's own concurrent requests must be ordered, else they can double-book *themselves* or overshoot their quota. This is per-student, not global, so it shards perfectly.
3. **Total order of conflicting decisions across students** — two students racing for the last seat. Someone must win. This needs a *linearization point*, not a lock.

The design below separates these so that (1) and (2) never touch disk, and (3) is cheap.

---

## 1. Data layout: make the hot path fit in cache

### 1.1 Seat counters — striped, padded, cache-line aligned

Each section's remaining seats live as `K` independent atomic counters, not one. A single `AtomicU32` per section is a contention point: under a herd, all threads spin on one cache line and the line ping-pongs between cores. That is the classic `MESI` storm — throughput *falls* as cores are added.

Striping trades exactness for throughput:
- A thread picks a stripe by `thread_id % K` (or a cheap hash), and CAS-decrements it.
- Total remaining = sum of stripes. Exact, no double-count.
- Contention drops by ~K, because threads on different stripes touch different cache lines.

**Padding is mandatory.** Two atomics in the same 64-byte line falsely share it. Every stripe sits in its own `#[repr(align(64))]` wrapper. On x86-64 the line is 64 bytes; on Apple Silicon it is 128 (and prefetching is 128), so align to 128 to be safe across typical servers.

Cost of striping: a stripe can be empty while the section still has seats elsewhere. Mitigation — *victim selection*: on a failed CAS, rescan other stripes before declaring sold-out. The formal proof covers exactly this: `progress` says a seat exists ⟹ *some* stripe is enabled; `no_oversell` says grants never exceed capacity regardless of stripe choice.

### 1.2 Timetable conflict check — one `u64` AND

This is the trick worth having. Represent a student's occupied week pattern as a 64-bit mask (weeks 1..64). A section's week pattern is also a mask.

```
conflict_on_weeks = (student_mask & section_mask) != 0
```

One load, one `AND`, one compare. No loops, no allocation, no branch misprediction. Odd/even weeks, week ranges `[lo,hi]`, and single-week courses all compile down to a mask at *write* time (when the timetable is published), so the read path pays nothing.

Day + period is a second, separate check: same day, overlapping period range. Cheap integer compares. The two combine into `overlap`.

**The key lemma** (proved): `conflictFree (x :: xs) = conflictFree xs && xs.all (not ∘ overlap x)`. That is, adding a section to a timetable needs only a single linear pass over the student's current schedule — you never re-check the whole pairwise matrix. This is what makes the check O(schedule size) instead of O(n²), and it is what the incremental allocator relies on.

### 1.3 Per-student state — sharded, no global lock

A student's current schedule, credit total, and quota counters live in a shard keyed by `student_id`. Requests for the same student are serialized by a per-shard mutex (or better: an epoch-guarded single-writer handoff). Different students never contend.

This is the crucial sharding decision: **the only genuinely global contention is a single section's seat count.** Everything else is per-student and therefore embarrassingly parallel.

---

## 2. The linearization point

Under "first request wins", every seat decision needs a single point in time at which it is deemed to have happened. Without one, two nodes can both believe they won.

The design uses **CAS on the stripe as the linearization point**, and this is enough *because the constraint check is a pure function of state that only the CAS mutates in a way that matters*.

Sequence for one request:

1. Read student's schedule (immutable snapshot pointer, RCU-style).
2. Check temporal conflict against the section — pure, read-only, no lock.
3. Check plan/quota/GPA rules — pure, read-only against a versioned snapshot.
4. **CAS-decrement the section stripe.** ← linearization point. If it fails, retry a bounded number of stripes; if all empty, reject "sold out".
5. If step 5 *succeeds*, publish the updated student schedule.

The subtlety: between (2) and (4), another thread could add a conflicting section to the *same student*. That is prevented not by a lock but by the per-student shard serialization from §1.3 — a student's requests are ordered before they reach the seat CAS. So the temporal check cannot go stale for *that* student.

Cross-student races are benign by construction: two students taking the last seat is resolved by the CAS; one wins, one retries. The loser's temporal check is still valid because the winning student's schedule change does not affect the loser's timetable.

**This is the core soundness argument**, and it is exactly what the Lean allocator proof and the Z3 concurrency model check.

---

## 3. Disk I/O: never on the decision path

Your instinct here is right and it is the highest-value part of the design.

The rule: **the request handler never calls `write()`.** It performs the in-memory decision, then hands an immutable event to a lock-free MPSC queue. A separate thread owns the disk.

### 3.1 Write path

```
request handler  ──push event──▶  lock-free MPSC ring  ──pop batch──▶  WAL writer thread
   (no syscall)                     (cache-line aligned)                  (batched, group-commit)
```

**Group commit** is the throughput win: the writer drains everything currently queued, serializes it into one contiguous buffer, and issues a *single* `write()` + `fdatasync()`. Under load, one fsync amortizes over hundreds of requests. Naive per-request `fsync` would cap you at disk-IOPS; group commit turns that into one sync per batch.

`fdatasync` not `fsync` — we do not need mtime updates. On a WAL file this is meaningfully cheaper.

### 3.2 Why the handler is safe to not wait

This is where the durability question bites, and it must be answered honestly rather than hand-waved:

- A request acked **before** its event is fsynced is *lost* on crash.
- That is acceptable **only if** losing it cannot cause **overselling**.

The Lean `Recovery` proof establishes precisely this: replaying any prefix of the log yields a state satisfying `taken ≤ cap`. A crash truncates the log to a prefix; therefore the recovered state never oversells. The student simply re-requests, and idempotency (by request id) prevents a double-charge if the event *did* land.

So the guarantee is: **at-most-once effect, at-least-once delivery, never oversell.** That is the right trade for a flash-sale semantic — better to tell one student "retry" than to hand out 41 seats in a 40-seat room.

### 3.3 Physical instability

- WAL on a separate physical device from the DB/checkpoint volume.
- `O_DIRECT` or at least `O_APPEND` with preallocated extents to avoid metadata stalls.
- Periodic checkpoint = snapshot of the seat table + log truncation. The `replay_append` homomorphism proves checkpointing is sound: replaying `l1 ++ l2` equals replaying `l2` after `l1`.
- Battery-backed RAID controller or NVMe with power-loss protection is the actual answer to "server physical instability" — software can only narrow the window, not close it.

---

## 4. Surviving the synchronized start

This is the part that a purely lock-free design does *not* solve, and it deserves direct treatment.

At T=0, N students fire simultaneously. Even at 10M requests/sec of pure CAS, you have a **network and accept-queue** problem long before a counter problem.

Mitigations, in order of impact:

1. **Admission control / queueing.** Accept at a bounded rate; return `429 + Retry-After` with jitter. Shedding load is strictly better than degrading everyone.
2. **Jittered open times per cohort.** Do not open all sections at one instant. Stagger by department/grade over seconds. This is a *policy* change that costs nothing and removes the herd.
3. **Pre-warming.** Load the seat table, section masks, and rule snapshots into RAM before T=0. The hot path must have zero cold-cache misses at the moment of the spike.
4. **Separate the read path.** Most traffic at T=0 is *browsing* (what's left?). Serve that from a read-only snapshot, cacheable, possibly at the edge. Only the actual claim hits the write path.
5. **Idempotency keys.** Every request carries a client-generated id; the server dedupes. This is what makes retries safe under a herd, and it is proved (`dedup_idempotent`).

Point 2 is the one I would push hardest on: **the synchronized window is a policy choice, not a physical necessity.** Most of the "vulnerability" you describe evaporates if the institution stops opening everything at 08:00:00 sharp.

---

## 5. What is proved, and what is not

Being explicit, because a proof that overstates itself is worse than no proof.

**Proved (machine-checked, see `formal/`):**

| Claim | Where | Meaning |
|---|---|---|
| `no_oversell` | Lean + Rocq | Any sequence of successful acquisitions grants ≤ capacity |
| `acquire_inv` | Lean + Rocq | The capacity invariant is preserved by every step |
| `progress` | Lean + Rocq | A free seat ⟹ some stripe accepts (no false sold-out) |
| `striped_refines_counter` | Lean | Striping is observationally a single counter |
| `weekMask_spec` | Lean | The `u64` mask equals the semantic week predicate |
| `weeksInter_iff` | Lean | Mask intersection ⟺ exists a shared week |
| `conflictFree_cons` | Lean + Agda | Incremental check = full pairwise check |
| `overlap_comm` | Lean + Agda | Conflict is symmetric (no order-dependent bugs) |
| `replay_inv` / `replay_prefix_safe` | Lean | Crash at any log prefix never oversells |
| `replay_append` | Lean | Checkpoint + incremental replay is sound |
| `dedup_idempotent` | Lean | Retries cannot double-charge |
| concurrency safety | Z3 BMC | No interleaving oversells; the non-atomic variant *does* (model has teeth) |

**NOT proved — and you should know it:**

- **Lock-freedom / wait-freedom as a liveness property.** `progress` is the *safety* shadow of it: a free seat implies some stripe is enabled. It does not prove that a specific thread makes progress in bounded steps under a specific scheduler. A real wait-free proof needs a fairness/scheduler model and is a much larger undertaking. I am not going to claim it.
- **The actual Rust implementation.** The proofs are about an abstract model. Refinement from the Rust code to the model is not established; that would need a tool like Verus or Iris. The model is faithful *by construction and by review*, not by proof.
- **Performance.** No claim is proved about throughput. Striping and group commit are standard techniques with well-understood behavior, but the numbers must be measured on your hardware.
- **The policy layer** (GPA rules, plan requirements). These are encoded as pure predicates and are proved only to be *deterministic and read-only*, not correct as institutional policy.
- **Distributed multi-node consistency.** The design as proved is single-node. Multi-node needs consensus (Raft) on the seat table, which changes the cost model entirely.

---

## 6. Honest weaknesses of this design

- Striping makes "sold out" slightly approximate at the stripe level — a thread may see its stripe empty while seats exist elsewhere. Mitigated by victim rescan, proved not to cause oversell, but it *can* cause a spurious retry.
- The per-student shard lock is a lock. It is fine (per-student, uncontended in the common case) but it is not lock-free, and under a pathological workload (one student spamming) it serializes that student.
- Group commit bounds durability latency to the batch interval. A crash loses up to one batch. The `crash_bounded_loss` theorem makes this precise rather than pretending otherwise.
- 64-week mask caps a course at 64 weeks — fine for a semester, wrong for a multi-year program. Needs a wider mask or a fallback.
