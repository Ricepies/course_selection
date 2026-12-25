# Course Selection System

A high-contention course selection system combining:

- **`design/`** — Architecture, linearization argument, and operations/failure analysis (`DESIGN.md`, `OPERATIONS.md`).
- **`formal/`** — Machine-checked proofs across **Lean 4**, **Rocq**, **Z3** bounded model checks, and **TLA+/TLC** (`verify_all.sh`).
- **`impl/`** — Zero-dependency Rust core prototypes:
  - Lock-free striped, 128-byte cache-line-aligned seat allocator (`src/alloc.rs`).
  - Bitmask timetable conflict checking (`src/alloc.rs`).
  - Bounded-queue, group-commit WAL writer with CRC32-framed records and stateful idempotent crash recovery (`src/wal.rs`).
  - Multi-core contention benchmark (`src/bin/contention.rs`).
- **`app/`** — Full server-rendered web application (Axum + Maud + SQLite WAL + vendored Material Web components, no CDN or JS build step):
  - Role-based auth with Argon2id passwords and in-memory cookie sessions.
  - Cohort (`tag`) course plans with pipe-delimited transactional batch import (`/admin/tag/{id}/plan/batch`).
  - Elective GPA gate, elective quota, timetable conflict check, and idempotent enrollment.
  - All enrollment/drop endpoints (`/enroll`, `/drop`, `/engine/enroll`, `/engine/drop`) share one durable compact WAL + in-memory engine; a background applier projects committed records to SQLite in batches (WAL log fsynced before acknowledgement).
  - Admin controls: cohort create/delete, student cohort assignment/removal, inline GPA and section capacity editing, seat-count invariant indicator, and recent decisions audit log.
  - Operational & JSON endpoints: `GET /healthz`, `GET /api/sections`, `GET /api/me/schedule`.

## Quick Start

### Run with Docker Compose

```bash
docker compose up --build
```

Serves the app on `http://127.0.0.1:8080` (override with `PORT=...`). The SQLite database (WAL + `synchronous=FULL`) is persisted in the `course-data` volume at `/data`. The container exposes `/healthz` as its healthcheck.

### Run the web app

```bash
cd app
cargo run --release
```

By default it listens on `http://127.0.0.1:8080` and creates `course_select.db` with demo data:

- Student: `alice` / `student123` (Cohort `CS-2024-A`, GPA 4.20)
- Student: `bob` / `student123` (Cohort `CS-2024-A`, GPA 3.10)
- Student: `carol` / `student123` (Cohort `CS-2024-B`, GPA 4.80)
- Student: `dave` / `student123` (Cohort `CS-2024-B`, GPA 2.40)
- Admin: `admin` / `admin123`

Environment variables: `ADDR` (default `127.0.0.1:8080`), `DB_PATH` (default `course_select.db`), `STATIC_DIR` (default `static`), ``ENROLL_BATCH_SIZE` (default `1024` for the durable log writer), `ENROLL_BATCH_WINDOW_MS` (default `0`; coalesces concurrent requests before group fsync/reply), `LOG_PATH` (default `<DB_PATH>.fastlog`), `ENROLL_SYNC` (`full` default for SQLite connections; `normal` is an explicit opt-in for SQLite but the durable log itself always fsyncs before acknowledging).

### Run tests

```bash
cargo test --manifest-path app/Cargo.toml
cargo test --manifest-path impl/Cargo.toml
```

### Run the contention benchmark

```bash
cargo run --release --manifest-path impl/Cargo.toml --bin contention
```

### Verify all formal proofs

```bash
bash formal/verify_all.sh
```

Requires `lean`, `coqc`, `z3`, and `java` (for TLC) in `PATH`.

## License

Licensed under the [GNU Affero General Public License v3.0 (AGPL-3.0)](LICENSE).
