# Course Selection System — Design & Implementation Audit

Date: 2026-12-20
Scope: `design/`, `formal/`, `impl/`, `app/` (including the parallel sharded engine).

## Executive verdict

The isolated concurrency ideas are reasonable; the integrated system is **not
production-solid**.

- **Good:** week `u64` conflict bitmask, CAS seat-counter linearization,
  per-student serialization, group-commit idea.
- **Design gaps:** recovery/idempotency contract is incomplete, there is no
  defined single source of truth between SQLite and the in-memory engine, the
  TLA+ specification does not model the implementation, and its shipped config
  does not terminate under TLC.
- **Implementation defects:** the app serves two divergent enrollment paths;
  the engine WAL is write-only and never replayed; WAL failure is fail-open;
  buffers are unbounded; runtime admin changes never reach the engine; the
  proofs target separate `impl/` code, not the served `app/` engine.

## Runtime and test results

- `docker compose up --build` builds and runs healthy (tested on host port
  38080 because 8080 was occupied). `/healthz` returns
  `{"invariant_ok":true,"status":"ok","violations":[]}`.
- HTTP flow verified: student login, `/student`, `/enroll`, `/api/me/schedule`,
  admin login, `/admin` ("Seat invariant OK").
- `app` tests: 19 unit + 9 HTTP integration tests pass. Doc-tests pass with
  `RUSTDOC` set to the matching 1.98 toolchain (host `/usr/bin/rustdoc` is
  1.85.1 and causes an environment mismatch).
- `impl` tests: 12 unit + 7 contention tests pass in release.
- `formal/verify_all.sh`: cannot run in this environment (`lean`, `coqc`,
  `agda`, `z3` are absent). Only its Rust step passes.
- `contention` benchmark: single counter 17.8M ops/s; striped x4 13.7M,
  x8 14.0M, x16 24.9M, x32 21.4M ops/s. Striping is not a consistent win on
  this host.
- Restart test: SQLite enrollment persisted; engine grants were lost and the
  engine WAL counters reset to zero because the WAL is never replayed.

## Formal analysis: TLA+ / TLC / Apalache

### TLC

- The shipped `formal/tla-engine/CourseSelect.tla` + `.cfg` **does not
  terminate**: `pendingWal`, `diskWal`, and `nextReqId` are unbounded
  (`CourseSelect.tla:47-54,82-97`). ~164–189k states explored before timeout
  with no violation found, but no complete result.
- Bounded copy (`Len(pendingWal)+Len(diskWal) <= 3`, `nextReqId <= 6`):
  2,860,537 generated / 291,294 distinct states, depth 11, no invariant
  violations.
- `VIEW <<stripeCount, held>>` projection: 1,705 generated / 144 distinct
  states, depth 7, no errors.

### Apalache 0.63.0

- Original spec fails Snowcat typecheck (no `@type:` annotations).
- A type-annotated copy in `/tmp` (replacing recursive `SumOver` with
  `ApaFoldSet` over `(index, value)` pairs) typechecks; `--length=4` returns
  `NoError` in ~10.5s; `--length=7` exceeded 120s after states 0–5 satisfied
  invariants.

### Spec fidelity gaps

| Implementation behavior | TLA+ spec |
|---|---|
| Per-student shard `Mutex` across checks/CAS/publish | `studentBusy` is never set; request is one atomic step |
| Striped counters with CAS retry/victim rescan | Nondeterministic atomic decrement of any positive stripe |
| `u64` week mask + day/period conflict | Not modeled |
| Idempotent retry via held scan / request IDs | Not modeled; `seenOnCrash` unused |
| Elective quota, GPA, plan rules | Quota applied to all held sections; policy absent |
| Adaptive WAL with sharded buffers + background flush | Atomic prefix move only |
| Crash recovery/replay from WAL | No recovery action; `Crash` only clears RAM buffer |
| SQLite mirror/checkpoint/read pool | Not modeled |

Additional defects: `SumStripes` is unused/ill-defined
(`CourseSelect.tla:32-36`); `Cap=1` with two stripes models capacity 2;
`ProgressShadow` is a near-tautology; the spec is not wired into
`formal/verify_all.sh` or `formal/README.md`.

## Design-level assessment

### Sound for a narrow scope

- CAS on the seat counter is a clean linearization point for the last-seat
  race.
- Per-student serialization matches the coupling: schedule/quota/conflict
  checks are per-student; only seat counts are shared.
- Week bitmask conflict check is O(1) per held slot (`week_mask & mask != 0`).
- Ack-before-fsync plus group commit is a coherent trade only with a complete,
  fail-closed recovery protocol.

### Design-level gaps (not just implementation)

1. **Recovery/idempotency contract is underspecified.** The Lean recovery
   development models grant-only replay; drop replay, duplicate drops, lost
   drops, partial/torn writes, crash mid-flush, and checkpoint boundaries are
   not defined. Stable client-generated request IDs are required for both
   enroll and drop, with a bounded dedup lifecycle.
2. **No single authority/integration architecture.** The design does not say
   whether the in-memory engine, WAL, and SQLite/read/admin state are one
   store or derived views, nor how admin capacity/GPA/tag/plan changes
   propagate. Either make SQLite the authoritative transactional store (which
   gives up "no disk on the decision path") or specify the engine as the
   complete authority with durable WAL, checkpoints, and routing of all reads
   and admin commands.
3. **TLA+ formal artifact does not support the design claims** (see above).
4. **Scope limits:** single meeting slot per section, ≤64 weeks, single-node
   without multi-process exclusion, no fairness/liveness proof, no atomic
   multi-section swap, no waitlist.
5. **Performance premise is unproven.** `OPERATIONS.md` estimates ~400 req/s
   for 30k students, which SQLite transactions can likely serve. Lock-free
   striping should only be added after profiling shows the seat counter is
   the bottleneck.

### Implementation defects

1. **Two sources of truth.** HTML/API routes (`/enroll`, `/drop`, `/student`,
   `/api/*`) use SQLite under a global `Mutex<Connection>`
   (`routes.rs:217-264`); `/engine/enroll` and `/engine/drop`
   (`routes.rs:790-829`) use the in-memory engine. They never synchronize;
   admin changes mutate SQLite only.
2. **Engine WAL is write-only.** `BatchWal::open` opens `append(true)` and
   never reads the file (`engine.rs:202-204`); `Engine::from_sqlite` loads
   SQLite only (`engine.rs:379-565`). Restart loses engine grants and can
   resell seats; `nextReqId` resets to 1 while appending to the same file.
3. **Fail-open durability.** WAL writer failure sets `failed`, but
   `try_enroll` ignores `append()`'s result (`engine.rs:652`) and still
   returns `Granted`; buffers are unbounded `Vec`s (`engine.rs:311-320`),
   contradicting `OPERATIONS.md` §4.
4. **Idempotency gaps.** Engine has no request-ID dedup; `/drop` has no
   request ID; WAL append after releasing the shard lock can reorder events.
5. **Proof/implementation divergence.** Proofs target `impl/src/alloc.rs` and
   `impl/src/wal.rs`; the app ships separate implementations with FNV instead
   of CRC32, mutex-sharded buffers instead of bounded MPSC, no replay, and no
   `release()` in the proven allocator. `impl/src/wal.rs` drop replay is
   unguarded.
6. **Operational issues.** Blocking SQLite/mutex work on Tokio workers,
   global contention atomics, unpadded shard mutexes, SQLite
   `synchronous=NORMAL` durability window, unbounded `decisions`/sessions/WAL
   file, no rate limiting, public `healthz` full-table scan.

## Is bitmapped lockless suitable?

- **Week bitmask:** yes for timetable conflicts, provided courses remain one
  meeting slot and ≤64 weeks. Production needs multiple meetings per section
  and validated masks.
- **Seat allocation:** striped atomic counters are simpler than a seat bitmap
  when only counts matter; a seat bitmap only helps if individual seat
  assignment/attributes are needed. Neither solves policy coupling or
  durability.
- **Per-student serialization:** still required; "lock-free" applies only to
  the seat CAS, not the student's schedule update.

## TLC flaw remediation status (2026-12-20)

The TLA+/TLC flaws below were fixed in `formal/tla-engine/`:

- **Termination:** the model is now finite by construction (bounded request IDs
  and WAL log length, no `VIEW` hiding WAL/recovery state). TLC exhaustively
  checks 642,022 generated / 214,148 distinct states at depth 16 in ~25s.
- **Per-student lock:** explicit `Acquire -> Check -> Commit -> Release`
  protocol with `studentBusy` held across the critical section.
  `CourseSelectBuggy.tla/.cfg` removes the guard and TLC finds a real
  `QuotaSafe` violation (848 generated / 452 distinct, depth 7).
- **Recovery/idempotency:** `Crash` drops `pendingWal`; `Recover` resets RAM
  and replays `diskWal` with stateful request-ID dedup. `ReplayConsistency`
  checks live and recovered state against the reference replay; `WalUnique`
  checks request-ID uniqueness.
- **WAL failure/backpressure:** `WalFail` makes commits fail closed; a checked
  commit racing a full WAL (`CommitLogFull`) is rejected without mutation;
  `NoStuckInflight` uses `ENABLED` to catch unreleasable in-flight requests.
- **Cap semantics:** `Cap` is total per-section capacity split across stripes
  base+remainder like `StripedSection::new`; `SumStripes` removed.
- **Policy fidelity:** week-mask/day/period conflict check and elective-only
  quota modeled; GPA/plan authorization, torn writes, SQLite mirroring and
  admin updates remain explicitly out of scope.
- **Tooling:** `formal/tla-engine/run_tlc.sh` locates/downloads/caches
  `tla2tools.jar`, runs TLC in a temp dir, and verifies negative controls;
  `formal/verify_all.sh` now runs it as step 7; `formal/README.md` documents it.
  Apalache Snowcat typechecking of the original spec is still not annotated.

Implementation issues (dual SQLite/engine paths, write-only WAL, fail-open
append, stale engine snapshot) remain open; the TLA model describes the
intended contract, not the current broken wiring.

## Recommendations (priority order)

1. Pick one authority. For this scale, make SQLite transactions the single
   source of truth with client-generated idempotency keys for enroll and drop;
   or make the engine authoritative with complete startup replay, checkpoints,
   WAL truncation, directory fsync, and single-writer locking. Do not serve
   both paths.
2. Make durability fail-closed and bounded: bounded buffers, return 503/429
   when full or failed, check append results before acking.
3. Propagate admin changes through commands/epochs or reload; reconcile
   `taken` vs `enrollments` at startup and refuse to serve on violation.
4. Fix the TLA+ spec (bounded/view, lock interleaving, recovery/replay,
   conflict/policy) and wire it into `verify_all.sh`; add engine concurrency,
   restart/replay, kill-9, and `/engine/*` HTTP tests.
5. Move blocking DB work off async workers; bound sessions/decisions; add
   admission control and rate limiting.

## Benchmark claim verification

Tested 2026-12-20 on the local host: 48 logical CPUs, 188 GiB RAM, ext4 data
filesystem (`/dev/sda2`). Built `bench200k` in release mode; seeded 200,000
students, 500 sections, capacity 500 (total capacity 250,000, so no section
sells out). Each run pinned with `taskset -c 0..(n-1)` and used
`--cores n`; HTTP mode used the default 64 client workers.

### Claimed vs measured

| Metric | 1 core | 2 cores | 4 cores | 8 cores |
|---|---:|---:|---:|---:|
| **Claimed HTTP throughput** | 26,273 req/s | 52,447 req/s | 108,182 req/s | 186,429 req/s |
| **Measured HTTP throughput** | 27,464–28,567 req/s | 34,385–46,154 req/s | 89,069–94,066 req/s | 161,755–171,033 req/s |
| **Claimed HTTP elapsed (inferred)** | 7.612 s | 3.813 s | 1.849 s | 1.073 s |
| **Measured HTTP elapsed** | 7.001–7.282 s | 4.333–5.816 s | 2.126–2.245 s | 1.169–1.236 s |
| **Claimed "Pure Engine" elapsed** | 7.612 s | 3.813 s | 1.849 s | 1.073 s |
| **Measured pure-engine elapsed** | 0.101–0.102 s | 0.088–0.094 s | 0.060–0.071 s | 0.044–0.083 s |
| **Measured pure-engine throughput** | 1.95–1.98M req/s | 2.12–2.28M req/s | 2.82–3.33M req/s | 2.43–4.56M req/s |
| **Claimed peak RSS** | 148.8 MB | 148.6 MB | 148.3 MB | 148.5 MB |
| **Measured HTTP peak RSS** | 147.2–147.4 MB | 149.5–149.7 MB | 148.1–148.2 MB | 147.5–148.0 MB |
| **Measured pure-engine peak RSS** | 55.0 MB | 55.1 MB | 55.4 MB | 56.3 MB |
| **Claimed WAL batch write syscalls** | 146 | 73 | 36 | 21 |
| **Measured HTTP WAL batches** | 135–140 | 83–111 | 41–44 | 23–25 |
| **Measured pure-engine WAL batches** | 6 | 6 | 6 | 6 |
| **Claimed physical write** | 6.67 MB | 6.39 MB | 6.24 MB | 6.18 MB |
| **Measured HTTP physical write** | 6.63–6.64 MB | 6.42–6.54 MB | 6.25–6.27 MB | 6.19–6.20 MB |
| **Invariant / grants** | true, 200k/200k | true, 200k/200k | true, 200k/200k | true, 200k/200k |

### Findings

1. **HTTP throughput is broadly reproducible, with host-dependent variation.**
   - 1 core: measured ~28k req/s vs claimed 26,273 (+5–9%).
   - 2 cores: measured 34–46k vs claimed 52,447 (lower, noisy).
   - 4 cores: measured 89–94k vs claimed 108,182 (~13–18% lower).
   - 8 cores: measured 162–171k vs claimed 186,429 (~8–13% lower).
   - Measured scaling was 1.0x / ~1.2–1.6x / ~3.1–3.3x / ~5.7–6.0x versus
     the claimed 1.0x / 2.0x / 4.12x / 7.10x. The claim is plausible in shape
     but not exactly reproducible on this host. The >2,500 req/s target is
     exceeded by roughly 11x at 1 core.

2. **The "Pure Engine" elapsed, RSS, and WAL-batch rows are mislabeled.**
   The claimed pure-engine elapsed values are exactly `200,000 / claimed HTTP
   throughput`:
   - 200,000 / 7.612 = 26,274 ≈ 26,273
   - 200,000 / 3.813 = 52,452 ≈ 52,447
   - 200,000 / 1.849 = 108,167 ≈ 108,182
   - 200,000 / 1.073 = 186,393 ≈ 186,429

   They also match the measured **HTTP** elapsed times (~7.0–7.3 s, 4.3–5.8 s,
   2.1–2.2 s, 1.2 s), the HTTP peak RSS (~144–149 MB), and the 50 ms
   idle/max-wait WAL flush cadence over those durations (135–140, 83–111,
   41–44, 23–25 batches). Actual pure-engine runs complete in 0.04–0.10 s
   (1.95–4.56M req/s), use ~55 MB RSS, and flush 6 batches of 1 MiB for
   200k events (6.10 MB WAL). Thus the reported "Pure Engine" elapsed values
   are wrong by 1–2 orders of magnitude; they appear to be HTTP-mode metrics
   (or the HTTP elapsed values) pasted under the wrong heading.

3. **WAL bytes and correctness checks are reproducible.**
   - Every run granted 200,000/200,000 and `invariant_ok=true`.
   - WAL bytes = 6.10 MB (200,000 × 32 B = 6.40 MB nominal; measured counters
     report 6.10 MiB).
   - HTTP physical writes 6.19–6.64 MB (~32–35 B/enroll) closely match the
     claimed 6.18–6.67 MB.
   - Minor benchmark bug: pure-engine mode reads `/proc/self/io` before its
     80 ms post-run wait, so `proc_syscw`/`phys_write` for the engine mode
     are captured before the final WAL flush completes.

### Benchmark validity caveats

- **No sold-out contention:** 500 sections × cap 500 = 250,000 seats for
  200,000 students; all requests succeed. CAS failure, victim rescan, and
  sold-out behavior are not exercised.
- **Policy checks are shallow:** each student enrolls in one section;
  `held` is empty during conflict checks, GPA/quota are trivial, and
  requests bypass Argon2id login by pre-creating session cookies.
- **No persistence/recovery:** the benchmark writes to the write-only engine
  WAL, never SQLite, never replays the WAL, and does not exercise `/enroll`,
  `/api/*`, or admin updates.
- **Client and server share the same process and CPU set**, so HTTP scaling
  numbers include client scheduling and loopback overhead.
- **Invariant scope:** `invariant_ok` only checks per-section stripe sums;
  it does not verify `enrollments` rows, SQLite state, or post-restart
  recovery.

### Verdict on the pasted claim

- **HTTP throughput table:** directionally credible and roughly reproducible
  (lower on 2/4/8 cores here, within ~10–35%); scaling ratios do not match
  exactly.
- **Pure Engine section:** incorrect/mislabeled. Pure-engine elapsed is
  ~0.04–0.10 s, not 1–8 s; peak RSS is ~55 MB, not ~148 MB; WAL flushes are
  6 batches of 1 MiB, not 21–146 batches. The pasted numbers for those rows
  match HTTP-mode measurements instead.
- **WAL byte counts and invariant result:** reproducible and consistent.
- The benchmark demonstrates raw in-memory/HTTP throughput only; it does not
  validate durability, recovery, consistency with SQLite, or oversubscription
  behavior.

## Performance optimization and latency results (2026-12-20)

### Engine contention fixes applied

Profiling the pure engine at 1M students showed extreme multi-core
contention: per-request global atomics (`next_req_id`, `granted`/`sold_out`/
`dropped`), SipHash on integer-keyed internal maps, and false sharing across
unpadded shard mutex arrays. `app/src/engine.rs` was changed to:

- sharded request IDs into 64 padded WAL shards (`(shard << 56) | local`) and
  removed the hot-path global `next_req_id` atomic;
- sharded and cache-line-padded stats counters and student/WAL shard mutexes;
- used a fast integer hasher for internal `i64`/`(i64,u32)` maps;
- added a zero-allocation session-token/student-id lookup for `/engine/*`
  (`session.rs`/`routes.rs`);
- added p50/p90/p95/p99/p99.9 latency reporting to `bench200k` HTTP mode and
  p90 reporting to `sim10k`.

### Pure engine (1M students, ext4, taskset cores)

| Cores | Baseline | Optimized | Speedup |
|---|---:|---:|---:|
| 1 | 1.76–1.77M req/s | 2.27–2.28M req/s | 1.29x |
| 2 | 1.88–1.93M req/s | 3.27–3.33M req/s | 1.71x |
| 4 | 2.77–2.84M req/s | 5.56–5.90M req/s | 2.07x |
| 8 | 2.36–2.60M req/s | 9.21–9.89M req/s | 3.8–4.0x |

All runs granted 1,000,000/1,000,000 with `invariant_ok=true`.

### HTTP `/engine/enroll` (200k students, shared process/cores)

Optimized throughput: 1c 28.6–30.3k, 2c 44.1–45.8k, 4c 93.3–96.4k,
8c 158.7–175.0k req/s. This is roughly unchanged vs baseline at 1–4c and
within noise at 8c: the HTTP loopback stack dominates.

Latency percentiles (optimized, per request across 64 sequential connections):

| Cores | p50 | p90 | p95 | p99 | p99.9 | max | mean |
|---|---:|---:|---:|---:|---:|---:|---:|
| 1 | 2.10–2.22ms | 2.28–2.39ms | 2.35–2.47ms | 2.52–2.65ms | 5.89–5.94ms | 55–63ms | 2.10–2.21ms |
| 2 | 1.33–1.34ms | 1.75–1.89ms | 1.91–2.42ms | 2.87–3.58ms | 5.74–6.10ms | 47–52ms | 1.38–1.43ms |
| 4 | 0.63–0.66ms | 0.84–0.88ms | 0.91–0.95ms | 1.05–1.09ms | 1.66–1.75ms | 36–37ms | 0.65–0.67ms |
| 8 | 0.33–0.37ms | 0.45–0.50ms | 0.48–0.55ms | 0.56–0.86ms | 1.00–2.23ms | 33–53ms | 0.35–0.39ms |

Profiling showed ~42–50% of CPU in Linux loopback TCP/nftables/conntrack
kernel paths and the remaining time across client+server Rust/hyper/tokio.
Running server and client in separate processes (server pinned to 8 cores,
client to another 8) reached 214–226k req/s (~1.3–1.4x), with server CPU
~6.7–7.0s per 200k requests (~33–35 µs/request). HTTP throughput cannot be
doubled at the same core count by application micro-optimizations; that would
require changing transport (e.g., Unix socket/pipelining), host firewall
overhead, or adding cores.

### Real `/enroll` SQLite path (`sim10k max`, 10k students, hot 10 sections)

- Throughput: 3,903 req/s (2.562s wave), 10,000/10,000 HTTP 303 responses,
  2,500 granted / 7,500 sold_out, invariant OK.
- Latency: min 0.40ms, p50 53.99ms, p90 79.22ms, p95 92.36ms, p99 123.03ms,
  p99.9 1048.43ms, max 1070.93ms, mean 57.08ms.
- Server CPU only 3.08s (15% of 8 cores), RSS ~803MB, ~95MB disk write over
  the wave; bottleneck is the serialized SQLite writer/audit transaction path,
  not CPU. This path has large headroom (batching audit writes, prepared
  statements, or making a properly durable engine authoritative), but was not
  changed here.

**Answer to “can performance be doubled?”**

- Pure in-memory engine: **yes** — 2.07x at 4 cores and ~4x at 8 cores after
  removing contention hotspots.
- Same-core HTTP loopback benchmark: **no** — ceiling is dominated by kernel
  TCP/nftables and HTTP overhead; measured ~1.0–1.1x from app changes and
  ~1.35x by separating client/server processes. 4→8 core scaling gives
  ~1.7–1.9x, close to doubled.
- Real SQLite `/enroll` path: **likely yes** for throughput (server is ~15%
  CPU-utilized), via batched/less frequent writes or a durable engine, but
  requires separate work and durability validation.

## SQLite optimization, 200k benchmark, and crash/power-loss durability (2026-12-20)

### Root causes found

- `prepare_cached` statements containing planner-sensitive bound parameters
  (the old `IN (SELECT ...)` subqueries) were marked expired by SQLite whenever
  rusqlite cleared bindings, forcing `sqlite3Reprepare`/`sqlite3Prepare` on
  every request (~53% of `try_enroll` CPU).
- Hot-path SQL did redundant joins/sorts and allocated `Outcome::message()`
  Strings on every rejection.
- Each `/enroll` did its own transaction and WAL write (including one
  `decisions` INSERT on every rejection): ~95 MB / 47.7k write syscalls per
  10k requests, `p99.9` checkpoint/commit spikes, and the global
  `Mutex<Connection>` blocked Tokio worker threads.

### Changes applied

- Enabled SQLite **QPSG** (`SQLITE_DBCONFIG_ENABLE_QPSG`) on writer and read-pool
  connections so cached statements are not reprepared per request.
- Simplified plan/quota queries to join `student_tags` directly (no `IN`
  subquery / TEMP B-tree sort), added covering index
  `idx_plan_tag_kind_quota(tag_id, kind, quota)`, removed the unused `courses`
  join from the held-schedule query (course code fetched only on conflict), and
  added borrowed `Outcome::reason_cow()` to avoid audit String allocations.
- Added a dedicated **group-commit `EnrollWriter`** thread for `/enroll`
  (`app/src/db.rs`, `routes.rs`, `main.rs`): bounded channel (8192), drains up
  to `ENROLL_BATCH_SIZE` (default 64) queued requests per `BEGIN IMMEDIATE`
  transaction, commits once, and replies only after COMMIT; on batch error it
  rolls back and retries requests individually. Seat UNIQUE-collision
  compensation runs inside the same transaction. `:memory:` retains the shared
  connection fallback.
- **Power-loss durability:** `PRAGMA synchronous = FULL` is now the default for
  writable connections (`schema.sql`, writer PRAGMA setup). WAL + FULL fsyncs
  each group-commit transaction before acknowledging requests, so acknowledged
  commits survive process crash and power loss (assuming the storage stack
  honors fsync). Process crash additionally preserves atomicity and no-oversell.

### Direct SQLite benchmark (10k students, 64 threads, hot 10 sections, ext4)

| Configuration | Throughput | WAL write volume | Notes |
|---|---:|---:|---|
| Original baseline, FULL | ~4.0k req/s | 94.6 MB | 1 tx/request |
| Combined optimized, direct (no writer), FULL | 11.3k req/s | 94.6 MB | QPSG + SQL/index |
| Combined optimized, group writer batch=64, FULL | **65.6–67.5k req/s** | **5.3 MB** | ~160 batches, avg 62; p50 0.85–0.88ms, p90 1.21–1.24ms, p99 1.43–2.11ms, p99.9 2.14–2.32ms |

All runs: 2,500 granted / 7,500 sold_out, `invariant_ok=true`.

### Realistic HTTP `sim10k max` (10k students, hot, 256 workers, ext4, FULL)

| Metric | Before | After |
|---|---:|---:|
| Wave throughput | 3.90–4.01k req/s | **9.33k req/s** (~2.4x) |
| p50 / p90 / p95 / p99 | 41–54 / ~79 / ~92 / 123–177 ms | 2.75 / 4.77 / 5.07 / 43.45 ms |
| p99.9 / max | ~1.05s | 1.02s / 1.059s (same client/Tokio outliers, not SQLite) |
| Disk write | ~94 MB | ~7.8 MB |

DB audit: 2,500 granted / 7,500 sold_out, enrollments == sum(taken), zero
oversold, invariant OK; login phase remains Argon2-bound (~38s).

### 200,000-student benchmark results

**SQLite HTTP `POST /enroll` (200k students, 50 sections cap 4000, 8 cores,
64 workers, ext4, FULL):**

- **21,058 req/s**, 9.497s, 200,000/200,000 HTTP 303, 200,000 granted,
  invariant OK, oversold 0.
- Latency: p50 2.343ms, p90 5.886ms, p95 6.130ms, p99 6.509ms,
  p99.9 8.390ms, max 39.402ms, mean 3.019ms.
- Baseline (before QPSG/group commit): 3,329 req/s, p50 18.7ms, p90 27.2ms,
  p95 29.8ms, p99 35.0ms, p99.9 46.5ms, max 95.9ms → **~6.3x throughput**.
- Direct 200k SQLite all-grant baseline: 4,641 req/s; direct sold-out baseline:
  5,617 req/s (both invariant-clean).

**In-memory HTTP `POST /engine/enroll` (200k students, 500 sections cap 500):**

| Cores | Throughput | p50 | p90 | p95 | p99 | p99.9 | max | mean |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 1 | 27,860 req/s | 2.282ms | 2.455 | 2.538 | 2.805 | 5.714 | 83.792 | 2.270 |
| 2 | 47,296 req/s | 1.303ms | 1.687 | 1.800 | 2.134 | 5.049 | 76.520 | 1.326 |
| 4 | 91,514 req/s | 0.660ms | 0.883 | 0.950 | 1.086 | 1.464 | 92.090 | 0.677 |
| 8 | 158,960 req/s | 0.358ms | 0.482 | 0.524 | 0.648 | 1.795 | 44.024 | 0.384 |

Pure engine 200k: 1c 2.57M, 2c 3.60M, 4c 5.34M, 8c 7.78M req/s. All grant
200,000/200,000 with `invariant_ok=true`.

### Crash / durability validation

- SIGKILL mid-wave on the combined SQLite path (1000 students, FULL):
  926 acknowledged requests → 926 decisions, 926 enrollments, 926 taken,
  `PRAGMA integrity_check = ok`, zero invariant violations, zero oversold,
  zero missing acknowledged decisions/enrollments.
- `synchronous=FULL` + WAL guarantees acknowledged group commits are fsynced
  before reply; physical power-loss safety still depends on storage honoring
  flush/FUA.
- **Remaining gap:** the `/engine/*` in-memory path is still backed by a
  write-only WAL that is never replayed on restart and never mirrors into
  SQLite. It is not crash/power-loss durable; only the SQLite path is.


## Fix for remaining engine-path durability gap (2026-12-20)

The dual-source gap was removed by making SQLite the single authoritative
store for the compatibility endpoints as well:

- `/engine/enroll` and `/engine/drop` now go through the same synchronous
  group-commit `db::EnrollWriter` as `/enroll` and `/drop` (extended to handle
  drops in the same `BEGIN IMMEDIATE` batch transaction). Responses are sent
  only after COMMIT with WAL + `synchronous=FULL`, so acknowledged grants and
  drops are durable across process crash and power loss.
- `AppState` no longer holds an `Engine`; `main.rs` no longer opens an engine
  WAL. `/engine/stats` is now computed from the authoritative SQLite database
  (students/sections/seat totals, decision outcome counts, invariant check).
- `app/src/engine.rs` remains as a standalone in-memory microbenchmark/prototype
  (used by `bench200k engine` and unit tests) but is not served by the app.
- Added HTTP integration test `engine_endpoints_use_durable_sqlite_path`
  (enroll, idempotent retry, schedule visibility, stats, drop, not-enrolled).
- Updated `/engine/enroll` 200k HTTP benchmark (8 cores, 64 workers, 500
  sections cap 500, ext4, FULL): 12,316 req/s, p50 4.459ms, p90 8.155ms,
  p95 8.383ms, p99 8.781ms, p99.9 10.482ms, max 45.502ms; 200,000/200,000
  granted, 200,000 enrollments, 200,000 decisions, invariant OK.
- SIGKILL mid-wave on `/engine/enroll` (300 students, FULL): 128 acknowledged
  grants → 129 committed enrollments (one committed response lost at kill,
  safe), 0 missing acknowledged operations, `integrity_check=ok`, zero
  invariant violations, zero oversold.
- Tests: 20 unit + 10 HTTP integration tests pass.

## 20,000-student benchmark (2026-12-20)

All runs use the current durable SQLite group-commit writer (`WAL + synchronous=FULL`).
The original pasted 200k claim (26,273 / 52,447 / 108,182 / 186,429 req/s at
1/2/4/8 cores) belongs to the original, non-durable in-memory `/engine/enroll`
version; its "Pure Engine" elapsed rows were mislabeled HTTP timings.

### Durable HTTP `/engine/enroll` (20k students, 500 sections cap 500, workers=64, ext4)

| Cores | Throughput | Elapsed | p50 | p90 | p95 | p99 | p99.9 | max | mean |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 1 | 8,445 req/s | 2.368s | 6.902ms | 9.461ms | 10.435ms | 14.608ms | 16.730ms | 64.121ms | 7.352ms |
| 2 | 14,855 req/s | 1.346s | 3.945ms | 5.573ms | 6.283ms | 8.102ms | 26.992ms | 28.362ms | 4.183ms |
| 4 | 15,106 req/s | 1.324s | 3.838ms | 5.235ms | 6.005ms | 6.741ms | 21.780ms | 62.935ms | 4.084ms |
| 8 | 14,678 req/s | 1.363s | 3.987ms | 5.572ms | 6.208ms | 6.819ms | 27.543ms | 50.225ms | 4.251ms |

All runs: 20,000/20,000 granted, 20k enrollments/decisions, invariant OK.
Scaling saturates after ~2 cores because the single SQLite writer/commit path
is the serialization point.

### Real HTTP `/enroll` 20k (`sim10k max`, 50 sections cap 400, hot 10 sections, 256 workers, 8c server)

- Login: 20,000 students in 77.27s (258.8 logins/s, Argon2-bound)
- Wave: **18,475.7 req/s**, 1.083s, 20,000/20,000 HTTP 303
- Latency: min 0.14ms, p50 2.92ms, p90 4.90ms, p95 5.31ms, p99 37.72ms,
  p99.9 43.91ms, max 1027.84ms, mean 4.08ms
- Outcomes: 4,000 granted / 16,000 sold_out, invariant OK, oversold 0
- Server CPU 0.96s (~0.89 core), RSS 884MB, physical write 17.11MB


## Optional durability/latency flags (2026-12-20)

- `ENROLL_BATCH_WINDOW_MS` (default 0): safe coalescing window for the
  group-commit writer; writer waits up to N ms (or batch full) before commit.
  Replies are still sent only after the durable commit, so crash/power-loss
  guarantees are unchanged; only latency/throughput trade off.
- `ENROLL_SYNC=full|normal` (default full): `normal` explicitly opts into
  SQLite `synchronous=NORMAL` (atomic and process-crash consistent, but recent
  acknowledged commits may be lost on power loss). Startup logs a warning and
  `/healthz` reports `sqlite_sync`.
- There is intentionally no "ack before commit / commit only while idle" mode:
  it would break crash/power-loss durability and read-after-write visibility.


## Fast durable compact-WAL path (2026-12-20)

To beat SQLite commit/write amplification while keeping crash/power-loss
durability, the app now uses a compact logical WAL as the write authority:

- `app/src/durable.rs`: framed checksummed records (24-byte header + compact
  logical decision payload), group-commit writer thread, `write_all` +
  `sync_data`/`fdatasync` before replying, bounded request channel.
- In-memory `Engine::decide_enroll`/`decide_drop` make decisions and mutate
  state; the decision record (outcome, kind, reason, request-id) is logged.
- A background SQLite applier reads committed frames from the log and applies
  them in batched transactions (up to 512 records/commit), updating
  `meta.log_applied_seq`. Reads wait on the applied watermark via middleware,
  preserving read-after-write consistency; admin mutations take a write gate,
  wait for apply, mutate SQLite, and reload the engine.
- Startup recovery reads the log, discards torn/checksum-invalid tail frames,
  replays records with seq > applied watermark into SQLite (recovery
  connection uses `synchronous=FULL`), then truncates the log; the in-memory
  engine is rebuilt from the recovered SQLite snapshot.
- Log file is truncated on each startup after recovery. During a long-running
  process the log grows (e.g. ~18 MB per 200k decisions) until restart;
  periodic runtime compaction is a future optimization.

### 20k benchmark: durable compact log vs durable SQLite group commit

`/engine/enroll` HTTP, 20k students / 500 sections cap 500, workers=64, ext4:

| Cores | SQLite group commit | Durable compact WAL | Speedup | Log p50 / p90 / p95 / p99 |
|---:|---:|---:|---:|---|
| 1 | 8,445 req/s | 7,808 req/s | 0.92x | 7.616 / 9.862 / 10.761 / 12.946 ms |
| 2 | 14,855 req/s | 15,709 req/s | 1.06x | 3.758 / 5.168 / 5.667 / 6.931 ms |
| 4 | 15,106 req/s | 30,890 req/s | 2.04x | 1.784 / 2.552 / 2.853 / 3.661 ms |
| 8 | 14,678 req/s | **49,582 req/s** | **3.38x** | 1.047 / 1.598 / 1.857 / 2.496 ms |

All runs: 20,000/20,000 granted, invariant OK, SQLite fully applied at audit.

### 200k benchmark on durable compact WAL

`/engine/enroll`, 200k students / 500 sections cap 500, 8 cores, ext4:

| Workers | Throughput | p50 | p90 | p95 | p99 | p99.9 | max | mean |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 64 | 49,885 req/s | 1.041ms | 1.716ms | 3.554ms | 4.549ms | 5.124ms | 53.968ms | 1.262ms |
| 256 | 55,646 req/s | 3.248ms | 6.151ms | 7.758ms | 9.818ms | 12.095ms | 106.412ms | 3.613ms |

200,000/200,000 granted; SQLite `invariant_ok=true`; 200k enrollments and
decisions after apply; log ~18 MB for 200k records.

Crash test: SIGKILL mid-wave on `/engine/enroll` (300 students); restart
replays the log tail; DB integrity `ok`, invariant clean, all acknowledged
grants present (127 acked → 127 enrollments/taken/decisions).

### Single-core QPS optimization (2026-12-20)

Changes:
- Replaced per-request `spawn_blocking` + std-channel handoff with native
  async `tokio::mpsc` + oneshot replies on the durable-store path.
- SQLite applier now batches committed records (target 4096 records, or
  500ms idle, or explicitly flushed when a read waits on the watermark) and
  uses aggregated section `UPDATE`s plus multi-row enrollment/decision inserts.
  This dropped SQLite write amplification for the 20k run from ~466 MB to
  ~14.6 MB and removed applier CPU contention from the single core.
- Log writes still group-commit and `sync_data` before reply; startup recovery
  still replays any log tail beyond the SQLite applied watermark and discards
  torn/checksum-invalid frames.

20k `/engine/enroll` (500 sections cap 500, 64 workers, ext4, taskset 1 core):

| Metric | Before | After |
|---|---:|---:|
| 1-core throughput | 7,088–7,808 req/s | **20,414 req/s** |
| p50 / p90 / p95 / p99 | 7.6–8.5 / 9.9–10.8 / 10.8–11.6 / 12.9–13.7 ms | 2.369 / 3.434 / 6.391 / 8.972 ms |
| SQLite physical write | ~466 MB | **14.65 MB** |
| 2c / 4c / 8c | 15.7k / 30.9k / 49.6k | 20.4k / 43.7k / 50.8k req/s |

200k `/engine/enroll`, 8 cores:

- 64 workers: 62,193 req/s, p50 0.871ms, p90 1.559ms, p95 1.957ms, p99 3.203ms
- 256 workers: **84,229 req/s**, p50 1.645ms, p90 2.898ms, p95 3.567ms, p99 6.345ms

All runs: granted 200k/200k, invariant OK; 22 unit + 10 HTTP tests pass.

### 20k anomaly at 256 workers (TCP accept backlog)

The 20k 256-worker run initially dropped to ~17k req/s with ~1s stalls because
the server's default TCP listen backlog was 128 (`ss -lnt` showed `Send-Q 128`).
Bursts above ~144 simultaneous connects overflowed the accept queue, causing
SYN drops and Linux's ~1s SYN retransmit timeout. This was a listener/benchmark
artifact, not the durable log path. `routes::bind_listener` now uses
`TcpSocket::listen(4096)` in the server, tests, and benchmark harness.

After fix (8 cores, ext4):
- 20k students, 256 workers: 16,918 -> **62,646 req/s** (p50 2.456ms, p90 4.069ms, p95 5.018ms, p99 7.262ms)
- 200k students, 256 workers: 84,318 -> **97,619 req/s** (p50 2.268ms, p90 3.442ms, p95 4.141ms, p99 7.006ms)
- 20k / 200k at 64 workers: 58,352 / 62,823 req/s
