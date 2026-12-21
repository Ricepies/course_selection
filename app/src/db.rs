//! Database access.
//!
//! All writes go through SQLite in WAL mode. The important property is that a
//! seat grant is a single transaction which both increments `sections.taken`
//! and inserts the enrollment row, under a `CHECK (taken <= capacity)`
//! constraint. If the seat is gone, the transaction fails and nothing is
//! written -- there is no window where the count and the rows disagree.
//!
//! This is the database-level analogue of the atomic CAS proved in
//! `formal/lean-allocator/SeatAlloc.lean`: the linearization point is the
//! `UPDATE ... WHERE taken < capacity`.

use rusqlite::{params, Connection, OpenFlags, OptionalExtension, Row, TransactionBehavior};
use serde::Serialize;
use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};
use std::time::Instant;

pub type Db = Arc<Mutex<Connection>>;

/// PRAGMA configuration applied to every writable connection. `synchronous`
/// is selected separately from `ENROLL_SYNC` (default FULL).
const PRAGMAS: &str = "PRAGMA journal_mode = WAL;
PRAGMA busy_timeout = 5000;
PRAGMA temp_store = MEMORY;
PRAGMA cache_size = -16000;
PRAGMA foreign_keys = ON;";

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SyncMode {
    /// WAL + synchronous=FULL: every acknowledged commit is fsynced before the
    /// response is sent, surviving process crash and power loss.
    Full,
    /// WAL + synchronous=NORMAL: atomic and process-crash consistent, but the
    /// last committed transactions may be lost on OS crash/power loss.
    Normal,
}

impl SyncMode {
    pub fn as_str(self) -> &'static str {
        match self {
            SyncMode::Full => "full",
            SyncMode::Normal => "normal",
        }
    }
}

/// Read `ENROLL_SYNC` (default `full`). Unknown values fail safe to `full`.
pub fn sync_mode_from_env() -> SyncMode {
    match std::env::var("ENROLL_SYNC")
        .unwrap_or_default()
        .trim()
        .to_ascii_lowercase()
        .as_str()
    {
        "" | "full" => SyncMode::Full,
        "normal" | "relaxed" => SyncMode::Normal,
        other => {
            static ONCE: std::sync::Once = std::sync::Once::new();
            ONCE.call_once(|| {
                tracing::warn!("unknown ENROLL_SYNC value {other:?}; falling back to FULL durability")
            });
            SyncMode::Full
        }
    }
}

fn apply_sync_mode(conn: &Connection) -> rusqlite::Result<()> {
    match sync_mode_from_env() {
        SyncMode::Full => conn.execute_batch("PRAGMA synchronous = FULL;"),
        SyncMode::Normal => {
            static ONCE: std::sync::Once = std::sync::Once::new();
            ONCE.call_once(|| {
                tracing::warn!(
                    "ENROLL_SYNC=normal/relaxed: SQLite synchronous=NORMAL; acknowledged commits are atomic and survive process crash, but recent commits may be lost on OS crash or power loss"
                )
            });
            conn.execute_batch("PRAGMA synchronous = NORMAL;")
        }
    }
}

fn configure_connection(conn: &Connection) -> rusqlite::Result<()> {
    // QPSG keeps parameterized cached statements from being marked expired
    // (and fully reparsed/replanned) when rusqlite clears bindings on reuse.
    conn.set_db_config(rusqlite::config::DbConfig::SQLITE_DBCONFIG_ENABLE_QPSG, true)?;
    conn.execute_batch(PRAGMAS)?;
    apply_sync_mode(conn)
}

/// A pool of independent read-only SQLite WAL connections.
///
/// In WAL mode, readers never block the writer and the writer never blocks
/// readers. Sharing one `Mutex<Connection>` for both serialized every
/// `GET /student` behind every `POST /enroll`, leaving 7 of 8 CPU cores idle.
#[derive(Clone)]
pub struct ReadPool {
    conns: Arc<Vec<Mutex<Connection>>>,
    next: Arc<AtomicUsize>,
    fallback: Option<Db>,
}

impl ReadPool {
    pub fn open(path: &str, size: usize, fallback: Db) -> rusqlite::Result<Self> {
        if path == ":memory:" || size == 0 {
            return Ok(Self {
                conns: Arc::new(Vec::new()),
                next: Arc::new(AtomicUsize::new(0)),
                fallback: Some(fallback),
            });
        }
        let flags = OpenFlags::SQLITE_OPEN_READ_ONLY | OpenFlags::SQLITE_OPEN_NO_MUTEX;
        let mut conns = Vec::with_capacity(size);
        for _ in 0..size {
            let c = Connection::open_with_flags(path, flags)?;
            c.set_db_config(rusqlite::config::DbConfig::SQLITE_DBCONFIG_ENABLE_QPSG, true)?;
            c.execute_batch(
                "PRAGMA busy_timeout = 5000;
                 PRAGMA temp_store = MEMORY;
                 PRAGMA cache_size = -8000;
                 PRAGMA query_only = ON;",
            )?;
            conns.push(Mutex::new(c));
        }
        Ok(Self {
            conns: Arc::new(conns),
            next: Arc::new(AtomicUsize::new(0)),
            fallback: None,
        })
    }

    pub fn from_single(db: Db) -> Self {
        Self {
            conns: Arc::new(Vec::new()),
            next: Arc::new(AtomicUsize::new(0)),
            fallback: Some(db),
        }
    }

    pub fn acquire(&self) -> std::sync::MutexGuard<'_, Connection> {
        if let Some(fb) = &self.fallback {
            return fb.lock().unwrap();
        }
        let n = self.conns.len();
        let start = self.next.fetch_add(1, Ordering::Relaxed) % n;
        // Prefer an uncontended connection before blocking on the round-robin slot.
        for i in 0..n {
            if let Ok(guard) = self.conns[(start + i) % n].try_lock() {
                return guard;
            }
        }
        self.conns[start].lock().unwrap()
    }
}

pub fn open(path: &str) -> rusqlite::Result<Db> {
    let conn = Connection::open(path)?;
    conn.set_db_config(rusqlite::config::DbConfig::SQLITE_DBCONFIG_ENABLE_QPSG, true)?;
    conn.execute_batch(include_str!("schema.sql"))?;
    // schema.sql sets FULL; ENROLL_SYNC=normal can explicitly relax it.
    apply_sync_mode(&conn)?;
    Ok(Arc::new(Mutex::new(conn)))
}

// ------------------------------------------------------------ writer thread

/// Error returned by the group-commit writer.
#[derive(Debug)]
pub enum EnrollError {
    Db(rusqlite::Error),
    Closed,
}

impl std::fmt::Display for EnrollError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            EnrollError::Db(e) => write!(f, "{e}"),
            EnrollError::Closed => write!(f, "enroll writer is shut down"),
        }
    }
}

impl std::error::Error for EnrollError {}

impl From<rusqlite::Error> for EnrollError {
    fn from(e: rusqlite::Error) -> Self {
        EnrollError::Db(e)
    }
}

#[derive(Default)]
pub struct WriterStats {
    pub batches: AtomicU64,
    pub requests: AtomicU64,
    pub max_batch: AtomicU64,
    pub max_batch_us: AtomicU64,
}

#[derive(Debug)]
enum WriterOp {
    Enroll {
        student_id: i64,
        section_id: i64,
        request_id: String,
    },
    Drop {
        student_id: i64,
        section_id: i64,
    },
}

#[derive(Debug)]
enum WriterReply {
    Outcome(Outcome),
    Dropped(bool),
}

struct EnrollJob {
    op: WriterOp,
    reply: tokio::sync::oneshot::Sender<Result<WriterReply, EnrollError>>,
}

/// A dedicated SQLite writer thread that group-commits queued enrollment and
/// drop requests into a single transaction.
///
/// Every reply is sent only after the containing transaction commits -- and
/// with `synchronous = FULL` the WAL is fsynced before COMMIT returns -- so an
/// acknowledged request is durable across process crash and power loss. A
/// batch is drained opportunistically from the queue (no timer), so at low load
/// it degrades to one request per transaction; under load shared hot pages
/// (`sections`, `decisions` leaf, indexes) are written to the WAL once per
/// batch instead of once per request, and the fsync is amortized over the
/// whole batch.
#[derive(Clone)]
pub struct EnrollWriter {
    backend: WriterBackend,
    stats: Arc<WriterStats>,
}

#[derive(Clone)]
enum WriterBackend {
    Thread(tokio::sync::mpsc::Sender<EnrollJob>),
    /// Fallback for `:memory:` databases, which cannot be shared by a second
    /// SQLite connection. Preserves the previous single-connection behaviour.
    Shared(Db),
}

pub const WRITER_CHANNEL_CAPACITY: usize = 8192;

/// Optional coalescing window for group commit (`ENROLL_BATCH_WINDOW_MS`,
/// default 0). The writer still commits and fsyncs before replying; the window
/// only lets a batch wait briefly for more concurrent requests to arrive,
/// trading latency for fewer commits/fsyncs. It never acknowledges data before
/// the durable commit.
fn batch_window_from_env() -> std::time::Duration {
    let ms: u64 = std::env::var("ENROLL_BATCH_WINDOW_MS")
        .ok()
        .and_then(|s| s.trim().parse().ok())
        .unwrap_or(0);
    std::time::Duration::from_millis(ms.min(5_000))
}

impl EnrollWriter {
    pub fn start(path: &str, max_batch: usize) -> rusqlite::Result<Self> {
        Self::start_with_window(path, max_batch, batch_window_from_env())
    }

    pub fn start_with_window(
        path: &str,
        max_batch: usize,
        window: std::time::Duration,
    ) -> rusqlite::Result<Self> {
        let conn = Connection::open(path)?;
        configure_connection(&conn)?;
        Ok(Self::from_connection_with_window(conn, max_batch, window))
    }

    /// Start the dedicated writer for file databases, or fall back to the
    /// shared connection for `:memory:`.
    pub fn start_or_shared(path: &str, max_batch: usize, shared: Db) -> rusqlite::Result<Self> {
        if path == ":memory:" {
            return Ok(Self {
                backend: WriterBackend::Shared(shared),
                stats: Arc::new(WriterStats::default()),
            });
        }
        Self::start(path, max_batch)
    }

    pub fn from_connection(conn: Connection, max_batch: usize) -> Self {
        Self::from_connection_with_window(conn, max_batch, batch_window_from_env())
    }

    pub fn from_connection_with_window(
        conn: Connection,
        max_batch: usize,
        window: std::time::Duration,
    ) -> Self {
        let (tx, rx) = tokio::sync::mpsc::channel(WRITER_CHANNEL_CAPACITY);
        let stats = Arc::new(WriterStats::default());
        let stats_thread = stats.clone();
        let max_batch = max_batch.max(1);
        std::thread::Builder::new()
            .name("sqlite-enroll-writer".into())
            .spawn(move || writer_loop(conn, rx, max_batch, window, stats_thread))
            .expect("spawn sqlite writer thread");
        Self { backend: WriterBackend::Thread(tx), stats }
    }

    pub fn stats(&self) -> &Arc<WriterStats> {
        &self.stats
    }

    pub async fn enroll(
        &self,
        student_id: i64,
        section_id: i64,
        request_id: String,
    ) -> Result<Outcome, EnrollError> {
        let (reply, rx) = tokio::sync::oneshot::channel();
        match &self.backend {
            WriterBackend::Thread(tx) => {
                tx.send(EnrollJob {
                    op: WriterOp::Enroll { student_id, section_id, request_id },
                    reply,
                })
                .await
                .map_err(|_| EnrollError::Closed)?;
                match rx.await.map_err(|_| EnrollError::Closed)?? {
                    WriterReply::Outcome(o) => Ok(o),
                    WriterReply::Dropped(_) => Err(EnrollError::Closed),
                }
            }
            WriterBackend::Shared(db) => {
                let db = db.clone();
                tokio::task::spawn_blocking(move || {
                    let mut conn = db.lock().unwrap();
                    try_enroll(&mut conn, student_id, section_id, &request_id)
                })
                .await
                .map_err(|_| EnrollError::Closed)?
                .map_err(EnrollError::Db)
            }
        }
    }

    pub async fn drop_enrollment(
        &self,
        student_id: i64,
        section_id: i64,
    ) -> Result<bool, EnrollError> {
        let (reply, rx) = tokio::sync::oneshot::channel();
        match &self.backend {
            WriterBackend::Thread(tx) => {
                tx.send(EnrollJob {
                    op: WriterOp::Drop { student_id, section_id },
                    reply,
                })
                .await
                .map_err(|_| EnrollError::Closed)?;
                match rx.await.map_err(|_| EnrollError::Closed)?? {
                    WriterReply::Dropped(b) => Ok(b),
                    WriterReply::Outcome(_) => Err(EnrollError::Closed),
                }
            }
            WriterBackend::Shared(db) => {
                let db = db.clone();
                tokio::task::spawn_blocking(move || {
                    let mut conn = db.lock().unwrap();
                    drop_enrollment(&mut conn, student_id, section_id)
                })
                .await
                .map_err(|_| EnrollError::Closed)?
                .map_err(EnrollError::Db)
            }
        }
    }
}

fn run_job_tx(conn: &Connection, op: &WriterOp) -> rusqlite::Result<WriterReply> {
    match op {
        WriterOp::Enroll { student_id, section_id, request_id } => Ok(WriterReply::Outcome(
            try_enroll_tx(conn, *student_id, *section_id, request_id)?,
        )),
        WriterOp::Drop { student_id, section_id } => Ok(WriterReply::Dropped(
            drop_enrollment_tx(conn, *student_id, *section_id)?,
        )),
    }
}

fn writer_loop(
    mut conn: Connection,
    mut rx: tokio::sync::mpsc::Receiver<EnrollJob>,
    max_batch: usize,
    window: std::time::Duration,
    stats: Arc<WriterStats>,
) {
    use tokio::sync::mpsc::error::TryRecvError;
    while let Some(first) = rx.blocking_recv() {
        let mut jobs = Vec::with_capacity(max_batch.min(256));
        jobs.push(first);
        let deadline = if window.is_zero() {
            None
        } else {
            Some(Instant::now() + window)
        };
        while jobs.len() < max_batch {
            match rx.try_recv() {
                Ok(j) => jobs.push(j),
                Err(TryRecvError::Disconnected) => break,
                Err(TryRecvError::Empty) => {
                    let Some(dl) = deadline else { break };
                    let now = Instant::now();
                    if now >= dl {
                        break;
                    }
                    // Sleep briefly rather than busy-spinning while waiting
                    // for the optional coalescing window to fill.
                    let remaining = dl - now;
                    std::thread::sleep(remaining.min(std::time::Duration::from_micros(200)));
                }
            }
        }
        stats.batches.fetch_add(1, Ordering::Relaxed);
        stats.requests.fetch_add(jobs.len() as u64, Ordering::Relaxed);
        stats.max_batch.fetch_max(jobs.len() as u64, Ordering::Relaxed);

        let bt0 = std::time::Instant::now();
        let batch_res = run_enroll_batch(&mut conn, &jobs);
        stats.max_batch_us.fetch_max(bt0.elapsed().as_micros() as u64, Ordering::Relaxed);
        match batch_res {
            Ok(replies) => {
                for (job, reply) in jobs.into_iter().zip(replies) {
                    let _ = job.reply.send(Ok(reply));
                }
            }
            Err(_) => {
                // One bad statement should not fail unrelated requests in the
                // same batch: the batch was rolled back, so retry each request
                // on its own.
                let _ = conn.execute_batch("ROLLBACK");
                for job in jobs {
                    let res = run_job_tx(&conn, &job.op).map_err(EnrollError::Db);
                    let _ = job.reply.send(res);
                }
            }
        }
    }
}

fn run_enroll_batch(
    conn: &mut Connection,
    jobs: &[EnrollJob],
) -> rusqlite::Result<Vec<WriterReply>> {
    let tx = conn.transaction_with_behavior(TransactionBehavior::Immediate)?;
    let mut replies = Vec::with_capacity(jobs.len());
    for job in jobs {
        replies.push(run_job_tx(&tx, &job.op)?);
    }
    tx.commit()?;
    Ok(replies)
}

/// Verify the seat-count invariant against the enrollment table.
///
/// `sections.taken` is a denormalised count. Denormalised counts drift. This
/// checks every section and reports any where the cached count disagrees with
/// the actual number of rows -- run at startup, so a bug or a manual edit is
/// caught immediately rather than after students complain.
pub fn check_invariant(conn: &Connection) -> rusqlite::Result<Vec<(i64, i64, i64)>> {
    let mut stmt = conn.prepare(
        "SELECT s.id, s.taken, COUNT(e.id)
           FROM sections s LEFT JOIN enrollments e ON e.section_id = s.id
          GROUP BY s.id HAVING s.taken != COUNT(e.id)",
    )?;
    let rows = stmt
        .query_map([], |r| Ok((r.get(0)?, r.get(1)?, r.get(2)?)))?
        .collect::<Result<Vec<_>, _>>()?;
    Ok(rows)
}

#[derive(Debug, Serialize, Clone)]
pub struct UserRow {
    pub id: i64,
    pub username: String,
    pub role: String,
    pub display_name: String,
}

pub fn find_user(conn: &Connection, username: &str) -> rusqlite::Result<Option<(UserRow, String)>> {
    conn.query_row(
        "SELECT id, username, role, display_name, pw_hash FROM users WHERE username = ?1",
        params![username],
        |r| {
            Ok((
                UserRow {
                    id: r.get(0)?,
                    username: r.get(1)?,
                    role: r.get(2)?,
                    display_name: r.get(3)?,
                },
                r.get::<_, String>(4)?,
            ))
        },
    )
    .optional()
}

pub fn student_id_for_user(conn: &Connection, user_id: i64) -> rusqlite::Result<Option<i64>> {
    conn.query_row(
        "SELECT id FROM students WHERE user_id = ?1",
        params![user_id],
        |r| r.get(0),
    )
    .optional()
}

// ------------------------------------------------------------------ views

#[derive(Debug, Serialize, Clone)]
pub struct SectionView {
    pub section_id: i64,
    pub course_code: String,
    pub course_title: String,
    pub credits: i64,
    pub teacher: String,
    pub location: String,
    pub day: u8,
    pub period_lo: u8,
    pub period_hi: u8,
    pub week_lo: u32,
    pub week_hi: u32,
    pub weeks_odd: bool,
    pub weeks_even: bool,
    pub week_mask: u64,
    pub capacity: i64,
    pub taken: i64,
    pub kind: String,
    pub quota: i64,
    pub min_gpa: f64,
}

fn section_from_row(r: &Row) -> rusqlite::Result<SectionView> {
    // Indexed access avoids 19 column-name string lookups per row on the hot path.
    // Must match the column order of `SECTION_SELECT` and `enrolled_sections`.
    Ok(SectionView {
        section_id: r.get(0)?,
        course_code: r.get(1)?,
        course_title: r.get(2)?,
        credits: r.get(3)?,
        teacher: r.get(4)?,
        location: r.get(5)?,
        day: r.get(6)?,
        period_lo: r.get(7)?,
        period_hi: r.get(8)?,
        week_lo: r.get(9)?,
        week_hi: r.get(10)?,
        weeks_odd: r.get::<_, i64>(11)? == 1,
        weeks_even: r.get::<_, i64>(12)? == 1,
        week_mask: r.get::<_, i64>(13)? as u64,
        capacity: r.get(14)?,
        taken: r.get(15)?,
        kind: r.get(16)?,
        quota: r.get(17)?,
        min_gpa: r.get(18)?,
    })
}

const SECTION_SELECT: &str = "
SELECT sec.id AS section_id, c.code AS course_code, c.title AS course_title,
       c.credits, t.name AS teacher, sec.location, sec.day, sec.period_lo,
       sec.period_hi, sec.week_lo, sec.week_hi, sec.weeks_odd, sec.weeks_even,
       sec.week_mask, sec.capacity, sec.taken,
       MAX(tp.kind) AS kind, MAX(tp.quota) AS quota, MIN(tp.min_gpa) AS min_gpa
  FROM tag_plan tp
  JOIN sections sec ON sec.id = tp.section_id
  JOIN courses  c   ON c.id = sec.course_id
  JOIN teachers t   ON t.id = sec.teacher_id
";

/// The sections a student is *offered*: the union of the plans of all their
/// tags. A student with two tags sees both plans. When a section appears in
/// multiple tags, `required` takes precedence over `elective` (matching
/// `try_enroll`).
pub fn offered_sections(conn: &Connection, student_id: i64) -> rusqlite::Result<Vec<SectionView>> {
    let mut stmt = conn.prepare_cached(&format!(
        "{SECTION_SELECT}
          WHERE tp.tag_id IN (SELECT tag_id FROM student_tags WHERE student_id = ?1)
          GROUP BY sec.id
          ORDER BY kind DESC, c.code"
    ))?;
    let rows = stmt
        .query_map(params![student_id], section_from_row)?
        .collect::<Result<Vec<_>, _>>()?;
    Ok(rows)
}

/// Sections the student has already enrolled in.
pub fn enrolled_sections(conn: &Connection, student_id: i64) -> rusqlite::Result<Vec<SectionView>> {
    let mut stmt = conn.prepare_cached(
        "SELECT sec.id AS section_id, c.code AS course_code, c.title AS course_title,
                c.credits, t.name AS teacher, sec.location, sec.day, sec.period_lo,
                sec.period_hi, sec.week_lo, sec.week_hi, sec.weeks_odd, sec.weeks_even,
                sec.week_mask, sec.capacity, sec.taken,
                e.kind AS kind,
                COALESCE(MAX(tp.quota), 0) AS quota,
                COALESCE(MIN(tp.min_gpa), 0.0) AS min_gpa
           FROM enrollments e
           JOIN sections sec ON sec.id = e.section_id
           JOIN courses  c   ON c.id = sec.course_id
           JOIN teachers t   ON t.id = sec.teacher_id
           LEFT JOIN tag_plan tp
             ON tp.section_id = sec.id
            AND tp.tag_id IN (SELECT tag_id FROM student_tags WHERE student_id = ?1)
          WHERE e.student_id = ?1
          GROUP BY sec.id
          ORDER BY sec.day, sec.period_lo",
    )?;
    let rows = stmt
        .query_map(params![student_id], section_from_row)?
        .collect::<Result<Vec<_>, _>>()?;
    Ok(rows)
}

pub fn student_gpa(conn: &Connection, student_id: i64) -> rusqlite::Result<f64> {
    let mut stmt = conn.prepare_cached("SELECT gpa FROM students WHERE id = ?1")?;
    stmt.query_row(params![student_id], |r| r.get(0))
}

pub fn student_tags(conn: &Connection, student_id: i64) -> rusqlite::Result<Vec<(i64, String)>> {
    let mut stmt = conn.prepare_cached(
        "SELECT t.id, t.name FROM tags t
           JOIN student_tags st ON st.tag_id = t.id
          WHERE st.student_id = ?1 ORDER BY t.name",
    )?;
    let rows = stmt
        .query_map(params![student_id], |r| Ok((r.get(0)?, r.get(1)?)))?
        .collect::<Result<Vec<_>, _>>()?;
    Ok(rows)
}

/// The effective elective quota for a student: the maximum `quota` across the
/// elective rows of their tags. Zero means no elective requirement.
pub fn elective_quota(conn: &Connection, student_id: i64) -> rusqlite::Result<i64> {
    let mut stmt = conn.prepare_cached(
        "SELECT COALESCE(MAX(tp.quota), 0)
           FROM tag_plan tp
          WHERE tp.kind = 'elective'
            AND tp.tag_id IN (SELECT tag_id FROM student_tags WHERE student_id = ?1)",
    )?;
    stmt.query_row(params![student_id], |r| r.get(0))
}

pub fn elective_count(conn: &Connection, student_id: i64) -> rusqlite::Result<i64> {
    let mut stmt = conn.prepare_cached(
        "SELECT COUNT(*) FROM enrollments WHERE student_id = ?1 AND kind = 'elective'",
    )?;
    stmt.query_row(params![student_id], |r| r.get(0))
}

// --------------------------------------------------------------- decisions

#[derive(Debug, Clone, PartialEq)]
pub enum Outcome {
    Granted,
    AlreadyEnrolled,
    SoldOut,
    TimeConflict { with_code: String },
    QuotaExceeded { quota: i64 },
    GpaTooLow { required: f64, actual: f64 },
    NotInPlan,
}

impl Outcome {
    pub fn as_str(&self) -> &'static str {
        match self {
            Outcome::Granted => "granted",
            Outcome::AlreadyEnrolled => "already_enrolled",
            Outcome::SoldOut => "sold_out",
            Outcome::TimeConflict { .. } => "time_conflict",
            Outcome::QuotaExceeded { .. } => "quota_exceeded",
            Outcome::GpaTooLow { .. } => "gpa_too_low",
            Outcome::NotInPlan => "not_in_plan",
        }
    }

    /// Borrow static messages and only allocate when the message interpolates
    /// outcome-specific values. Used on the audit-log hot path.
    pub fn reason_cow(&self) -> std::borrow::Cow<'static, str> {
        use std::borrow::Cow;
        match self {
            Outcome::Granted => Cow::Borrowed("Enrolled successfully."),
            Outcome::AlreadyEnrolled => Cow::Borrowed("You are already enrolled in this section."),
            Outcome::SoldOut => Cow::Borrowed("No seats remaining in this section."),
            Outcome::TimeConflict { with_code } => {
                Cow::Owned(format!("This clashes with {} on your timetable.", with_code))
            }
            Outcome::QuotaExceeded { quota } => {
                Cow::Owned(format!("You have already used all {} elective slots.", quota))
            }
            Outcome::GpaTooLow { required, actual } => Cow::Owned(format!(
                "This elective requires a GPA of {:.2}; yours is {:.2}.",
                required, actual
            )),
            Outcome::NotInPlan => Cow::Borrowed("That section is not part of your course plan."),
        }
    }

    pub fn message(&self) -> String {
        self.reason_cow().into_owned()
    }
}

/// Attempt to enroll a student in a section.
///
/// Order of checks matters for the quality of the error message, and for
/// correctness the *seat* check must be inside the same transaction as the
/// insert. Steps:
///
/// 1. Is the section in the student's plan? (authorisation)
/// 2. Already enrolled? (idempotency -- retries are harmless)
/// 3. GPA gate for electives
/// 4. Elective quota
/// 5. Timetable conflict against currently-held sections
/// 6. Seat: `UPDATE ... WHERE taken < capacity` -- the linearization point
///
/// `request_id` makes the whole thing idempotent: a retried request hits the
/// UNIQUE constraint and is reported as `AlreadyEnrolled` rather than consuming
/// a second seat.
pub fn try_enroll(
    conn: &mut Connection,
    student_id: i64,
    section_id: i64,
    request_id: &str,
) -> rusqlite::Result<Outcome> {
    let tx = conn.transaction_with_behavior(TransactionBehavior::Immediate)?;
    match try_enroll_tx(&tx, student_id, section_id, request_id) {
        Ok(outcome) => {
            tx.commit()?;
            Ok(outcome)
        }
        Err(e) => {
            let _ = tx.rollback();
            Err(e)
        }
    }
}

/// Core enrollment attempt that runs inside a caller-owned transaction.
///
/// The caller must commit the transaction before acknowledging any success.
/// This lets the writer thread execute several requests in one transaction
/// (group commit) while keeping the seat CAS and decision log atomic with the
/// enrollment insert.
pub fn try_enroll_tx(
    conn: &Connection,
    student_id: i64,
    section_id: i64,
    request_id: &str,
) -> rusqlite::Result<Outcome> {
    // 1. In the student's plan? Fetch plan rule, candidate slot, and effective
    //    elective quota. A section can appear in several of the student's tags;
    //    select the same row as `ORDER BY kind DESC, min_gpa ASC LIMIT 1` in
    //    Rust to avoid a TEMP B-TREE sort.
    let plan_row: Option<(bool, f64, u8, u8, u8, u64, i64)> = {
        let mut stmt = conn.prepare_cached(
            "SELECT tp.kind, tp.min_gpa, sec.day, sec.period_lo, sec.period_hi,
                    sec.week_mask,
                    (SELECT COALESCE(MAX(tp2.quota), 0)
                       FROM tag_plan tp2
                       JOIN student_tags st2 ON st2.tag_id = tp2.tag_id
                      WHERE st2.student_id = ?2
                        AND tp2.kind = 'elective')
               FROM student_tags st
               JOIN tag_plan tp ON tp.tag_id = st.tag_id AND tp.section_id = ?1
               JOIN sections sec ON sec.id = tp.section_id
              WHERE st.student_id = ?2",
        )?;
        let mut best: Option<(bool, f64, u8, u8, u8, u64, i64)> = None;
        let mut rows = stmt.query(params![section_id, student_id])?;
        while let Some(r) = rows.next()? {
            let is_required = r.get_ref(0)?.as_str()? == "required";
            let row = (
                is_required,
                r.get(1)?,
                r.get(2)?,
                r.get(3)?,
                r.get(4)?,
                r.get::<_, i64>(5)? as u64,
                r.get(6)?,
            );
            let replace = match &best {
                None => true,
                Some((best_req, best_gpa, ..)) => {
                    (is_required && !*best_req)
                        || (is_required == *best_req && row.1 < *best_gpa)
                }
            };
            if replace {
                best = Some(row);
            }
        }
        best
    };
    let Some((is_required, min_gpa, day, period_lo, period_hi, week_mask, quota)) = plan_row
    else {
        log_decision(conn, student_id, section_id, &Outcome::NotInPlan)?;
        return Ok(Outcome::NotInPlan);
    };
    let kind = if is_required { "required" } else { "elective" };
    let candidate = crate::temporal::Slot {
        day,
        period_lo,
        period_hi,
        week_mask,
    };

    // Load current schedule once for already-enrolled, quota and conflict checks.
    let held: Vec<(i64, crate::temporal::Slot, bool)> = {
        let mut stmt = conn.prepare_cached(
            "SELECT e.section_id, sec.day, sec.period_lo, sec.period_hi,
                    sec.week_mask, e.kind
               FROM enrollments e
               JOIN sections sec ON sec.id = e.section_id
              WHERE e.student_id = ?1",
        )?;
        let rows = stmt.query_map(params![student_id], |r| {
            Ok((
                r.get::<_, i64>(0)?,
                crate::temporal::Slot {
                    day: r.get(1)?,
                    period_lo: r.get(2)?,
                    period_hi: r.get(3)?,
                    week_mask: r.get::<_, i64>(4)? as u64,
                },
                r.get_ref(5)?.as_str()? == "elective",
            ))
        })?;
        rows.collect::<Result<Vec<_>, _>>()?
    };

    // 2. Already enrolled? Covers retries and duplicate clicks.
    if held.iter().any(|(sid, _, _)| *sid == section_id) {
        log_decision(conn, student_id, section_id, &Outcome::AlreadyEnrolled)?;
        return Ok(Outcome::AlreadyEnrolled);
    }

    // 3. GPA gate (electives only).
    if kind == "elective" && min_gpa > 0.0 {
        let gpa: f64 = {
            let mut stmt = conn.prepare_cached("SELECT gpa FROM students WHERE id = ?1")?;
            stmt.query_row(params![student_id], |r| r.get(0))?
        };
        if gpa < min_gpa {
            let o = Outcome::GpaTooLow { required: min_gpa, actual: gpa };
            log_decision(conn, student_id, section_id, &o)?;
            return Ok(o);
        }
    }

    // 4. Elective quota.
    if kind == "elective" {
        let used = held.iter().filter(|(_, _, is_elec)| *is_elec).count() as i64;
        if quota > 0 && used >= quota {
            let o = Outcome::QuotaExceeded { quota };
            log_decision(conn, student_id, section_id, &o)?;
            return Ok(o);
        }
    }

    // 5. Timetable conflict against held sections.
    if let Some((conflict_sid, ..)) = held.iter().find(|(_, slot, _)| candidate.overlaps(slot)) {
        let with_code: String = {
            let mut stmt = conn.prepare_cached(
                "SELECT c.code FROM sections sec
                   JOIN courses c ON c.id = sec.course_id
                  WHERE sec.id = ?1",
            )?;
            stmt.query_row(params![conflict_sid], |r| r.get(0))?
        };
        let o = Outcome::TimeConflict { with_code };
        log_decision(conn, student_id, section_id, &o)?;
        return Ok(o);
    }

    // 6. Seat linearization point.
    let updated = {
        let mut stmt = conn.prepare_cached(
            "UPDATE sections SET taken = taken + 1
              WHERE id = ?1 AND taken < capacity",
        )?;
        stmt.execute(params![section_id])?
    };
    if updated == 0 {
        log_decision(conn, student_id, section_id, &Outcome::SoldOut)?;
        return Ok(Outcome::SoldOut);
    }

    // Insert enrollment. On a request_id UNIQUE collision, compensate the seat
    // increment inside the same transaction so group-commit batch items stay
    // isolated and a retry can never consume a second seat.
    let ins = {
        let mut stmt = conn.prepare_cached(
            "INSERT INTO enrollments (student_id, section_id, kind, request_id)
             VALUES (?1, ?2, ?3, ?4)",
        )?;
        stmt.execute(params![student_id, section_id, kind, request_id])
    };
    match ins {
        Ok(_) => {
            log_decision(conn, student_id, section_id, &Outcome::Granted)?;
            Ok(Outcome::Granted)
        }
        Err(e) if is_unique_violation(&e) => {
            let mut undo = conn.prepare_cached(
                "UPDATE sections SET taken = taken - 1 WHERE id = ?1 AND taken > 0",
            )?;
            undo.execute(params![section_id])?;
            Ok(Outcome::AlreadyEnrolled)
        }
        Err(e) => Err(e),
    }
}

fn is_unique_violation(e: &rusqlite::Error) -> bool {
    // SQLITE_CONSTRAINT_UNIQUE (2067) or SQLITE_CONSTRAINT_PRIMARYKEY (1555).
    matches!(e, rusqlite::Error::SqliteFailure(f, _)
        if f.code == rusqlite::ErrorCode::ConstraintViolation
            && (f.extended_code == 2067 || f.extended_code == 1555))
}

fn log_decision(conn: &Connection, student_id: i64, section_id: i64, o: &Outcome) -> rusqlite::Result<()> {
    let mut stmt = conn.prepare_cached(
        "INSERT INTO decisions (student_id, section_id, outcome, reason) VALUES (?1, ?2, ?3, ?4)",
    )?;
    stmt.execute(params![student_id, section_id, o.as_str(), o.reason_cow().as_ref()])?;
    Ok(())
}

/// Drop an enrollment inside a caller-owned transaction and return the seat.
pub fn drop_enrollment_tx(conn: &Connection, student_id: i64, section_id: i64) -> rusqlite::Result<bool> {
    let n = {
        let mut stmt = conn.prepare_cached(
            "DELETE FROM enrollments WHERE student_id = ?1 AND section_id = ?2",
        )?;
        stmt.execute(params![student_id, section_id])?
    };
    if n > 0 {
        {
            let mut stmt = conn.prepare_cached(
                "UPDATE sections SET taken = taken - 1 WHERE id = ?1 AND taken > 0",
            )?;
            stmt.execute(params![section_id])?;
        }
        {
            let mut stmt = conn.prepare_cached(
                "INSERT INTO decisions (student_id, section_id, outcome, reason)
                 VALUES (?1, ?2, 'dropped', 'Dropped by student; seat returned.')",
            )?;
            stmt.execute(params![student_id, section_id])?;
        }
    }
    Ok(n > 0)
}

/// Drop an enrollment and return the seat.
pub fn drop_enrollment(conn: &mut Connection, student_id: i64, section_id: i64) -> rusqlite::Result<bool> {
    let tx = conn.transaction_with_behavior(TransactionBehavior::Immediate)?;
    let dropped = drop_enrollment_tx(&tx, student_id, section_id)?;
    tx.commit()?;
    Ok(dropped)
}

/// Apply a parsed batch of course rows to a cohort plan in a single transaction.
///
/// Reuses existing courses (by code) and teachers (by name). Creates a new
/// section for each row and attaches it to `tag_id` via `tag_plan`. Because
/// everything runs in one transaction, any database error rolls back the entire
/// batch.
pub fn apply_batch(
    conn: &mut Connection,
    tag_id: i64,
    rows: &[crate::batch::BatchRow],
) -> rusqlite::Result<usize> {
    let tx = conn.transaction()?;
    for row in rows {
        tx.execute(
            "INSERT OR IGNORE INTO courses (code, title, credits) VALUES (?1, ?2, ?3)",
            params![row.code, row.title, row.credits],
        )?;
        let course_id: i64 = tx.query_row(
            "SELECT id FROM courses WHERE code = ?1",
            params![row.code],
            |r| r.get(0),
        )?;

        tx.execute(
            "INSERT OR IGNORE INTO teachers (name) VALUES (?1)",
            params![row.teacher],
        )?;
        let teacher_id: i64 = tx.query_row(
            "SELECT id FROM teachers WHERE name = ?1",
            params![row.teacher],
            |r| r.get(0),
        )?;

        let mask = row.week_mask() as i64;
        tx.execute(
            "INSERT INTO sections (course_id, teacher_id, capacity, location, day,
                                   period_lo, period_hi, week_lo, week_hi,
                                   weeks_odd, weeks_even, week_mask)
             VALUES (?1, ?2, ?3, ?4, ?5, ?6, ?7, ?8, ?9, ?10, ?11, ?12)",
            params![
                course_id,
                teacher_id,
                row.capacity,
                row.location,
                row.day as i64,
                row.period_lo as i64,
                row.period_hi as i64,
                row.week_lo as i64,
                row.week_hi as i64,
                row.weeks_odd as i64,
                row.weeks_even as i64,
                mask,
            ],
        )?;
        let section_id = tx.last_insert_rowid();

        tx.execute(
            "INSERT OR REPLACE INTO tag_plan (tag_id, section_id, kind, quota, min_gpa)
             VALUES (?1, ?2, ?3, ?4, ?5)",
            params![tag_id, section_id, row.kind, row.quota, row.min_gpa],
        )?;
    }
    tx.commit()?;
    Ok(rows.len())
}

#[derive(Debug, Clone)]
pub struct DecisionRow {
    pub id: i64,
    pub student_no: String,
    pub course_code: String,
    pub outcome: String,
    pub reason: String,
    pub at: String,
}

/// Recent enrollment/drop decisions for the admin audit log.
pub fn recent_decisions(conn: &Connection, limit: i64) -> rusqlite::Result<Vec<DecisionRow>> {
    let mut stmt = conn.prepare(
        "SELECT d.id,
                COALESCE(s.student_no, '#' || d.student_id) AS student_no,
                COALESCE(c.code, '#' || d.section_id) AS course_code,
                d.outcome, d.reason, d.at
           FROM decisions d
           LEFT JOIN students s ON s.id = d.student_id
           LEFT JOIN sections sec ON sec.id = d.section_id
           LEFT JOIN courses c ON c.id = sec.course_id
          ORDER BY d.id DESC
          LIMIT ?1",
    )?;
    let rows = stmt
        .query_map(params![limit], |r| {
            Ok(DecisionRow {
                id: r.get(0)?,
                student_no: r.get(1)?,
                course_code: r.get(2)?,
                outcome: r.get(3)?,
                reason: r.get(4)?,
                at: r.get(5)?,
            })
        })?
        .collect::<Result<Vec<_>, _>>()?;
    Ok(rows)
}

/// Update a section's capacity, refusing to shrink it below currently taken seats.
/// Returns `Ok(true)` if updated, `Ok(false)` if not found or `capacity < taken`.
pub fn update_section_capacity(conn: &Connection, section_id: i64, new_cap: i64) -> rusqlite::Result<bool> {
    if new_cap < 0 {
        return Ok(false);
    }
    let n = conn.execute(
        "UPDATE sections SET capacity = ?1 WHERE id = ?2 AND ?1 >= taken",
        params![new_cap, section_id],
    )?;
    Ok(n > 0)
}

/// Update a student's GPA on the 0..5 scale.
pub fn update_student_gpa(conn: &Connection, student_id: i64, new_gpa: f64) -> rusqlite::Result<bool> {
    if !(0.0..=5.0).contains(&new_gpa) || new_gpa.is_nan() {
        return Ok(false);
    }
    let n = conn.execute(
        "UPDATE students SET gpa = ?1 WHERE id = ?2",
        params![new_gpa, student_id],
    )?;
    Ok(n > 0)
}

/// Delete a cohort tag (cascades to `student_tags` and `tag_plan`).
pub fn delete_tag(conn: &Connection, tag_id: i64) -> rusqlite::Result<bool> {
    let n = conn.execute("DELETE FROM tags WHERE id = ?1", params![tag_id])?;
    Ok(n > 0)
}

/// Summary row for the read-only `/api/sections` JSON endpoint (admin view).
#[derive(Debug, Serialize, Clone)]
pub struct SectionSummary {
    pub section_id: i64,
    pub course_code: String,
    pub course_title: String,
    pub teacher: String,
    pub location: String,
    pub day: u8,
    pub period_lo: u8,
    pub period_hi: u8,
    pub week_lo: u32,
    pub week_hi: u32,
    pub weeks_odd: bool,
    pub weeks_even: bool,
    pub capacity: i64,
    pub taken: i64,
    pub remaining: i64,
}

pub fn all_sections_summary(conn: &Connection) -> rusqlite::Result<Vec<SectionSummary>> {
    let mut stmt = conn.prepare(
        "SELECT s.id, c.code, c.title, t.name, s.location,
                s.day, s.period_lo, s.period_hi,
                s.week_lo, s.week_hi, s.weeks_odd, s.weeks_even,
                s.capacity, s.taken
           FROM sections s
           JOIN courses c ON c.id = s.course_id
           JOIN teachers t ON t.id = s.teacher_id
          ORDER BY c.code, s.id",
    )?;
    let rows = stmt
        .query_map([], |r| {
            let cap: i64 = r.get(12)?;
            let taken: i64 = r.get(13)?;
            Ok(SectionSummary {
                section_id: r.get(0)?,
                course_code: r.get(1)?,
                course_title: r.get(2)?,
                teacher: r.get(3)?,
                location: r.get(4)?,
                day: r.get(5)?,
                period_lo: r.get(6)?,
                period_hi: r.get(7)?,
                week_lo: r.get(8)?,
                week_hi: r.get(9)?,
                weeks_odd: r.get::<_, i64>(10)? == 1,
                weeks_even: r.get::<_, i64>(11)? == 1,
                capacity: cap,
                taken,
                remaining: cap - taken,
            })
        })?
        .collect::<Result<Vec<_>, _>>()?;
    Ok(rows)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn mem() -> Connection {
        let c = Connection::open_in_memory().unwrap();
        c.execute_batch(include_str!("schema.sql")).unwrap();
        c
    }

    fn seed(c: &Connection, cap: i64, day: i64, plo: i64, phi: i64, mask: i64) -> i64 {
        // Unique code per section so a test can seed several.
        let n: i64 = c.query_row("SELECT COUNT(*) FROM courses", [], |r| r.get(0)).unwrap();
        c.execute(
            "INSERT INTO courses (code,title,credits) VALUES (?1,'Test',3)",
            params![format!("T{n}")],
        ).unwrap();
        let cid = c.last_insert_rowid();
        c.execute("INSERT INTO teachers (name) VALUES (?1)", params![format!("Teacher{n}")]).unwrap();
        let tid = c.last_insert_rowid();
        c.execute(
            "INSERT INTO sections (course_id,teacher_id,capacity,location,day,period_lo,period_hi,week_lo,week_hi,week_mask)
             VALUES (?1,?2,?3,'R',?4,?5,?6,1,64,?7)",
            params![cid, tid, cap, day, plo, phi, mask],
        ).unwrap();
        c.last_insert_rowid()
    }

    fn seed_student(c: &Connection, tag: &str) -> (i64, i64) {
        c.execute("INSERT INTO users (username,pw_hash,role,display_name) VALUES (?1,'x','student','S')",
                  params![format!("u{tag}")]).unwrap();
        let uid = c.last_insert_rowid();
        c.execute("INSERT INTO students (user_id,student_no,gpa) VALUES (?1,'S1',4.0)", params![uid]).unwrap();
        let sid = c.last_insert_rowid();
        c.execute("INSERT OR IGNORE INTO tags (name) VALUES (?1)", params![tag]).unwrap();
        let tid: i64 = c.query_row("SELECT id FROM tags WHERE name=?1", params![tag], |r| r.get(0)).unwrap();
        c.execute("INSERT INTO student_tags VALUES (?1,?2)", params![sid, tid]).unwrap();
        (sid, tid)
    }

    fn plan(c: &Connection, tag_id: i64, sec: i64, kind: &str) {
        c.execute("INSERT INTO tag_plan (tag_id,section_id,kind) VALUES (?1,?2,?3)",
                  params![tag_id, sec, kind]).unwrap();
    }

    #[test]
    fn cannot_oversell() {
        let mut c = mem();
        let sec = seed(&c, 1, 0, 1, 2, 0xFF);
        let (s1, t) = seed_student(&c, "A");
        plan(&c, t, sec, "required");
        // second student, different tag so no quota interference
        c.execute("INSERT INTO users (username,pw_hash,role,display_name) VALUES ('u2','x','student','S2')", []).unwrap();
        let u2 = c.last_insert_rowid();
        c.execute("INSERT INTO students (user_id,student_no,gpa) VALUES (?1,'S2',4.0)", params![u2]).unwrap();
        let s2 = c.last_insert_rowid();
        c.execute("INSERT INTO student_tags VALUES (?1,?2)", params![s2, t]).unwrap();

        assert_eq!(try_enroll(&mut c, s1, sec, "r1").unwrap(), Outcome::Granted);
        assert_eq!(try_enroll(&mut c, s2, sec, "r2").unwrap(), Outcome::SoldOut);
        let taken: i64 = c.query_row("SELECT taken FROM sections WHERE id=?1", params![sec], |r| r.get(0)).unwrap();
        assert_eq!(taken, 1);
        assert!(check_invariant(&c).unwrap().is_empty());
    }

    #[test]
    fn retry_is_idempotent() {
        let mut c = mem();
        let sec = seed(&c, 5, 0, 1, 2, 0xFF);
        let (s, t) = seed_student(&c, "A");
        plan(&c, t, sec, "required");
        assert_eq!(try_enroll(&mut c, s, sec, "same").unwrap(), Outcome::Granted);
        assert_eq!(try_enroll(&mut c, s, sec, "same").unwrap(), Outcome::AlreadyEnrolled);
        assert_eq!(try_enroll(&mut c, s, sec, "other").unwrap(), Outcome::AlreadyEnrolled);
        let taken: i64 = c.query_row("SELECT taken FROM sections WHERE id=?1", params![sec], |r| r.get(0)).unwrap();
        assert_eq!(taken, 1, "a retry must not consume a second seat");
        assert!(check_invariant(&c).unwrap().is_empty());
    }

    #[test]
    fn cross_student_request_id_collision_does_not_consume_seat() {
        let mut c = mem();
        let sec = seed(&c, 5, 0, 1, 2, 0xFF);
        let (s1, t) = seed_student(&c, "A");
        plan(&c, t, sec, "required");
        c.execute("INSERT INTO users (username,pw_hash,role,display_name) VALUES ('uB','x','student','S')", []).unwrap();
        let u2 = c.last_insert_rowid();
        c.execute("INSERT INTO students (user_id,student_no,gpa) VALUES (?1,'S2',4.0)", params![u2]).unwrap();
        let s2 = c.last_insert_rowid();
        c.execute("INSERT INTO student_tags VALUES (?1,?2)", params![s2, t]).unwrap();

        assert_eq!(try_enroll(&mut c, s1, sec, "shared").unwrap(), Outcome::Granted);
        assert_eq!(try_enroll(&mut c, s2, sec, "shared").unwrap(), Outcome::AlreadyEnrolled);
        let taken: i64 = c.query_row("SELECT taken FROM sections WHERE id=?1", params![sec], |r| r.get(0)).unwrap();
        assert_eq!(taken, 1, "unique request_id collision must return the seat");
        assert!(check_invariant(&c).unwrap().is_empty());

        assert_eq!(try_enroll(&mut c, s2, sec, "second").unwrap(), Outcome::Granted);
        let taken: i64 = c.query_row("SELECT taken FROM sections WHERE id=?1", params![sec], |r| r.get(0)).unwrap();
        assert_eq!(taken, 2);
        assert!(check_invariant(&c).unwrap().is_empty());
    }

    #[test]
    fn time_conflict_is_rejected() {
        let mut c = mem();
        let a = seed(&c, 5, 1, 1, 2, 0xFF);
        let b = seed(&c, 5, 1, 2, 3, 0xFF); // overlaps on day 1
        let (s, t) = seed_student(&c, "A");
        plan(&c, t, a, "required");
        plan(&c, t, b, "required");
        assert_eq!(try_enroll(&mut c, s, a, "r1").unwrap(), Outcome::Granted);
        match try_enroll(&mut c, s, b, "r2").unwrap() {
            Outcome::TimeConflict { .. } => {}
            o => panic!("expected conflict, got {o:?}"),
        }
        assert!(check_invariant(&c).unwrap().is_empty());
    }

    #[test]
    fn not_in_plan_is_rejected() {
        let mut c = mem();
        let a = seed(&c, 5, 1, 1, 2, 0xFF);
        let (s, _t) = seed_student(&c, "A");
        // no plan row for `a`
        assert_eq!(try_enroll(&mut c, s, a, "r1").unwrap(), Outcome::NotInPlan);
    }

    #[test]
    fn drop_returns_the_seat() {
        let mut c = mem();
        let sec = seed(&c, 1, 0, 1, 2, 0xFF);
        let (s, t) = seed_student(&c, "A");
        plan(&c, t, sec, "required");
        assert_eq!(try_enroll(&mut c, s, sec, "r1").unwrap(), Outcome::Granted);
        assert!(drop_enrollment(&mut c, s, sec).unwrap());
        let taken: i64 = c.query_row("SELECT taken FROM sections WHERE id=?1", params![sec], |r| r.get(0)).unwrap();
        assert_eq!(taken, 0);
        let decisions = recent_decisions(&c, 10).unwrap();
        assert_eq!(decisions[0].outcome, "dropped");
        assert_eq!(decisions[1].outcome, "granted");
        assert!(check_invariant(&c).unwrap().is_empty());
    }

    #[test]
    fn multi_tag_required_precedence_is_deterministic() {
        let mut c = mem();
        let sec = seed(&c, 5, 0, 1, 2, 0xFF);
        let (s, t1) = seed_student(&c, "TagA");
        c.execute("INSERT INTO tags (name) VALUES ('TagB')", []).unwrap();
        let t2 = c.last_insert_rowid();
        c.execute("INSERT INTO student_tags VALUES (?1,?2)", params![s, t2]).unwrap();

        // TagA marks it elective with min_gpa=4.5; TagB marks it required.
        c.execute(
            "INSERT INTO tag_plan (tag_id, section_id, kind, quota, min_gpa) VALUES (?1, ?2, 'elective', 2, 4.5)",
            params![t1, sec],
        ).unwrap();
        c.execute(
            "INSERT INTO tag_plan (tag_id, section_id, kind, quota, min_gpa) VALUES (?1, ?2, 'required', 0, 0.0)",
            params![t2, sec],
        ).unwrap();

        let offered = offered_sections(&c, s).unwrap();
        assert_eq!(offered.len(), 1);
        assert_eq!(offered[0].kind, "required");
        assert_eq!(offered[0].min_gpa, 0.0);
        assert_eq!(offered[0].quota, 2);

        // Should succeed even though student GPA is 4.0 < 4.5 because required wins.
        assert_eq!(try_enroll(&mut c, s, sec, "m1").unwrap(), Outcome::Granted);
        let enrolled = enrolled_sections(&c, s).unwrap();
        assert_eq!(enrolled.len(), 1);
        assert_eq!(enrolled[0].kind, "required");
    }

    #[test]
    fn drop_is_idempotent_and_frees_seat_for_waiting_student() {
        let mut c = mem();
        let sec = seed(&c, 1, 0, 1, 2, 0xFF);
        let (s1, t) = seed_student(&c, "WaitA");
        plan(&c, t, sec, "required");

        c.execute("INSERT INTO users (username,pw_hash,role,display_name) VALUES ('waitb','x','student','WaitB')", []).unwrap();
        let u2 = c.last_insert_rowid();
        c.execute("INSERT INTO students (user_id,student_no,gpa) VALUES (?1,'WB1',4.0)", params![u2]).unwrap();
        let s2 = c.last_insert_rowid();
        c.execute("INSERT INTO student_tags VALUES (?1,?2)", params![s2, t]).unwrap();

        assert_eq!(try_enroll(&mut c, s1, sec, "a1").unwrap(), Outcome::Granted);
        assert_eq!(try_enroll(&mut c, s2, sec, "b1").unwrap(), Outcome::SoldOut);

        // First drop returns the seat; second drop is a safe idempotent no-op.
        assert!(drop_enrollment(&mut c, s1, sec).unwrap());
        assert!(!drop_enrollment(&mut c, s1, sec).unwrap());
        let taken: i64 = c.query_row("SELECT taken FROM sections WHERE id=?1", params![sec], |r| r.get(0)).unwrap();
        assert_eq!(taken, 0);

        // Waiting student can now take the returned seat.
        assert_eq!(try_enroll(&mut c, s2, sec, "b2").unwrap(), Outcome::Granted);
        assert!(check_invariant(&c).unwrap().is_empty());
    }

    #[test]
    fn drop_frees_elective_quota_and_time_slot() {
        let mut c = mem();
        let e1 = seed(&c, 5, 0, 1, 2, 0xFF);
        let e2 = seed(&c, 5, 0, 1, 2, 0xFF); // same time slot as e1
        let (s, t) = seed_student(&c, "Quota");
        c.execute(
            "INSERT INTO tag_plan (tag_id, section_id, kind, quota, min_gpa) VALUES (?1, ?2, 'elective', 1, 0.0)",
            params![t, e1],
        ).unwrap();
        c.execute(
            "INSERT INTO tag_plan (tag_id, section_id, kind, quota, min_gpa) VALUES (?1, ?2, 'elective', 1, 0.0)",
            params![t, e2],
        ).unwrap();

        assert_eq!(try_enroll(&mut c, s, e1, "e1").unwrap(), Outcome::Granted);
        assert_eq!(try_enroll(&mut c, s, e2, "e2").unwrap(), Outcome::QuotaExceeded { quota: 1 });

        assert!(drop_enrollment(&mut c, s, e1).unwrap());
        assert_eq!(try_enroll(&mut c, s, e2, "e2-retry").unwrap(), Outcome::Granted);
        assert!(check_invariant(&c).unwrap().is_empty());
    }
}
