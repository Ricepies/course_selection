//! Durable compact write-ahead log with in-memory enrollment decisions and an
//! asynchronous SQLite read-model applier.
//!
//! Write path: decisions are made in memory by `Engine`, encoded as compact
//! logical records, appended to a framed log file (checksummed), and group
//! `fdatasync`ed before the request is acknowledged. A background thread
//! applies committed records to SQLite in batches; reads wait for the applied
//! watermark before querying SQLite, preserving read-after-write consistency.
//! On startup, any durable records not yet applied to SQLite are replayed
//! idempotently (by sequence/watermark), then the log is truncated after a
//! durable SQLite commit.

use std::collections::HashMap;
use std::fs::{File, OpenOptions};
use std::io::{self, Read, Seek, SeekFrom, Write};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::{Arc, Condvar, Mutex};
use std::thread;
use std::time::{Duration, Instant};

use rusqlite::types::Value;
use rusqlite::{params, params_from_iter, Connection, OptionalExtension, TransactionBehavior};
use tokio::sync::{oneshot, watch};

use crate::db::Db;
use crate::engine::{DecisionRecord, Engine, FastOutcome};

const MAGIC: u32 = 0x4353_5741; // "CSWA"
const HEADER_LEN: usize = 20; // magic(4) + len(4) + checksum(4) + seq(8)
const MAX_PAYLOAD: usize = 64 * 1024;
const APPLY_TARGET: usize = 4096;
const APPLY_IDLE_FLUSH: Duration = Duration::from_millis(500);

#[derive(Debug)]
pub enum DurableError {
    Db(rusqlite::Error),
    Io(io::Error),
    Closed,
    Corrupt(String),
}

impl std::fmt::Display for DurableError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            DurableError::Db(e) => write!(f, "{e}"),
            DurableError::Io(e) => write!(f, "{e}"),
            DurableError::Closed => write!(f, "durable store is closed/failed"),
            DurableError::Corrupt(e) => write!(f, "durable store corrupt: {e}"),
        }
    }
}
impl std::error::Error for DurableError {}
impl From<rusqlite::Error> for DurableError {
    fn from(e: rusqlite::Error) -> Self { DurableError::Db(e) }
}
impl From<io::Error> for DurableError {
    fn from(e: io::Error) -> Self { DurableError::Io(e) }
}

#[derive(Debug, Clone)]
pub struct DecisionResult {
    pub outcome: FastOutcome,
    pub reason: String,
    pub kind: String,
    pub seq: u64,
}

impl DecisionResult {
    fn from_record(d: DecisionRecord, seq: u64) -> Self {
        Self { outcome: d.outcome, reason: d.reason, kind: d.kind, seq }
    }
}

impl From<DecisionRecord> for DecisionResult {
    fn from(d: DecisionRecord) -> Self {
        Self { outcome: d.outcome, reason: d.reason, kind: d.kind, seq: 0 }
    }
}

enum Job {
    Enroll {
        student_id: i64,
        section_id: i64,
        request_id: String,
        reply: oneshot::Sender<Result<DecisionResult, DurableError>>,
    },
    Drop {
        student_id: i64,
        section_id: i64,
        reply: oneshot::Sender<Result<DecisionResult, DurableError>>,
    },
    Reload {
        db: Db,
        reply: oneshot::Sender<Result<(), DurableError>>,
    },
}

pub struct DurableStore {
    tx: tokio::sync::mpsc::Sender<Job>,
    committed_seq: Arc<AtomicU64>,
    applied_rx: watch::Receiver<u64>,
    failed: Arc<AtomicBool>,
    flush_requested: Arc<AtomicBool>,
    wake: Arc<Condvar>,
    log_path: PathBuf,
}

impl DurableStore {
    pub fn open(db_path: &str, log_path: &str, db: &Db) -> Result<Self, DurableError> {
        let log_path = PathBuf::from(log_path);
        ensure_meta_table(db)?;
        let applied_seq = read_applied_seq(db)?;

        // Recover: parse valid frames; apply records with seq > applied_seq to
        // SQLite with synchronous=FULL before truncating the log.
        let (valid_records, max_seq) = read_log_records(&log_path)?;
        let mut max_applied = applied_seq;
        if valid_records.iter().any(|(seq, _)| *seq > applied_seq) {
            let mut conn = open_sqlite_conn(db_path, true)?;
            let tx = conn.transaction_with_behavior(TransactionBehavior::Immediate)?;
            for (seq, rec) in valid_records.iter().filter(|(seq, _)| *seq > applied_seq) {
                apply_record(&tx, rec)?;
                if *seq > max_applied { max_applied = *seq; }
            }
            set_applied_seq(&tx, max_applied)?;
            tx.commit()?;
        }
        let next_seq = max_seq.max(applied_seq).max(max_applied) + 1;
        // Safe to truncate: all valid records are committed in SQLite with FULL.
        {
            let f = OpenOptions::new().create(true).write(true).truncate(true).open(&log_path)?;
            f.sync_all()?;
            sync_parent(&log_path);
        }

        // Build the in-memory engine from the authoritative SQLite snapshot.
        let engine = {
            let conn = db.lock().unwrap();
            Engine::from_sqlite_snapshot(&conn)
                .map_err(|e| DurableError::Io(io::Error::new(io::ErrorKind::Other, e)))?
        };

        let (tx, rx) = tokio::sync::mpsc::channel::<Job>(16384);
        let committed_seq = Arc::new(AtomicU64::new(max_applied));
        let failed = Arc::new(AtomicBool::new(false));
        let flush_requested = Arc::new(AtomicBool::new(false));
        let committed_bytes = Arc::new(AtomicU64::new(0));
        let wake = Arc::new(Condvar::new());

        // Log writer/commit thread.
        {
            let log_path = log_path.clone();
            let committed_seq = committed_seq.clone();
            let committed_bytes = committed_bytes.clone();
            let failed = failed.clone();
            let wake = wake.clone();
            let window = batch_window_from_env();
            let max_batch = batch_size_from_env();
            let file = OpenOptions::new().create(true).append(true).open(&log_path)?;
            thread::Builder::new()
                .name("durable-log-writer".into())
                .spawn(move || {
                    writer_loop(file, rx, engine, next_seq, applied_seq, window, max_batch,
                                committed_seq, committed_bytes, wake, failed)
                })
                .expect("spawn durable log writer");
        }

        // Background SQLite applier thread.
        let (applied_tx, applied_rx) = watch::channel(max_applied);
        {
            let log_path = log_path.clone();
            let db_path = db_path.to_string();
            let committed_bytes = committed_bytes.clone();
            let failed = failed.clone();
            let wake = wake.clone();
            let flush_requested = flush_requested.clone();
            thread::Builder::new()
                .name("durable-sqlite-applier".into())
                .spawn(move || {
                    applier_loop(&db_path, &log_path, committed_bytes, wake,
                                 failed, flush_requested, applied_tx)
                })
                .expect("spawn sqlite applier");
        }

        Ok(Self { tx, committed_seq, applied_rx, failed, flush_requested, wake, log_path })
    }

    pub fn committed_seq(&self) -> u64 {
        self.committed_seq.load(Ordering::Acquire)
    }

    pub fn failed(&self) -> bool {
        self.failed.load(Ordering::Acquire)
    }

    pub fn log_path(&self) -> &Path { &self.log_path }

    pub async fn enroll(
        &self,
        student_id: i64,
        section_id: i64,
        request_id: String,
    ) -> Result<DecisionResult, DurableError> {
        if self.failed() { return Err(DurableError::Closed); }
        let (reply, rx) = oneshot::channel();
        self.tx
            .send(Job::Enroll { student_id, section_id, request_id, reply })
            .await
            .map_err(|_| DurableError::Closed)?;
        rx.await.map_err(|_| DurableError::Closed)?
    }

    pub async fn drop_enrollment(
        &self,
        student_id: i64,
        section_id: i64,
    ) -> Result<DecisionResult, DurableError> {
        if self.failed() { return Err(DurableError::Closed); }
        let (reply, rx) = oneshot::channel();
        self.tx
            .send(Job::Drop { student_id, section_id, reply })
            .await
            .map_err(|_| DurableError::Closed)?;
        rx.await.map_err(|_| DurableError::Closed)?
    }

    pub async fn reload_engine(&self, db: Db) -> Result<(), DurableError> {
        if self.failed() { return Err(DurableError::Closed); }
        let (reply, rx) = oneshot::channel();
        self.tx
            .send(Job::Reload { db, reply })
            .await
            .map_err(|_| DurableError::Closed)?;
        rx.await.map_err(|_| DurableError::Closed)?
    }

    pub async fn wait_applied(&self, target: u64) -> Result<(), DurableError> {
        let mut rx = self.applied_rx.clone();
        if *rx.borrow() < target {
            self.flush_requested.store(true, Ordering::Release);
            self.wake.notify_all();
        }
        loop {
            if self.failed() { return Err(DurableError::Closed); }
            if *rx.borrow() >= target { return Ok(()); }
            tokio::select! {
                changed = rx.changed() => {
                    if changed.is_err() {
                        return Err(DurableError::Closed);
                    }
                }
                _ = tokio::time::sleep(Duration::from_millis(50)) => {}
            }
        }
    }

    pub async fn flush_applied(&self) -> Result<(), DurableError> {
        let target = self.committed_seq();
        self.wait_applied(target).await
    }
}

fn batch_size_from_env() -> usize {
    std::env::var("ENROLL_BATCH_SIZE")
        .ok()
        .and_then(|s| s.trim().parse().ok())
        .unwrap_or(1024)
        .max(1)
        .min(16384)
}

fn batch_window_from_env() -> Duration {
    let ms: u64 = std::env::var("ENROLL_BATCH_WINDOW_MS")
        .ok()
        .and_then(|s| s.trim().parse().ok())
        .unwrap_or(0);
    Duration::from_millis(ms.min(5000))
}

fn open_sqlite_conn(db_path: &str, full_sync: bool) -> Result<Connection, DurableError> {
    let conn = Connection::open(db_path)?;
    conn.set_db_config(rusqlite::config::DbConfig::SQLITE_DBCONFIG_ENABLE_QPSG, true)?;
    let sync = if full_sync { "FULL" } else { "NORMAL" };
    conn.execute_batch(&format!(
        "PRAGMA journal_mode = WAL;
         PRAGMA synchronous = {sync};
         PRAGMA busy_timeout = 5000;
         PRAGMA temp_store = MEMORY;
         PRAGMA cache_size = -16000;
         PRAGMA foreign_keys = ON;"
    ))?;
    Ok(conn)
}

fn ensure_meta_table(db: &Db) -> Result<(), DurableError> {
    let conn = db.lock().unwrap();
    conn.execute_batch(
        "CREATE TABLE IF NOT EXISTS meta (key TEXT PRIMARY KEY, value TEXT NOT NULL);",
    )?;
    Ok(())
}

fn read_applied_seq(db: &Db) -> Result<u64, DurableError> {
    let conn = db.lock().unwrap();
    let v: Option<String> = conn
        .query_row("SELECT value FROM meta WHERE key = 'log_applied_seq'", [], |r| r.get(0))
        .optional()?;
    Ok(v.and_then(|s| s.parse().ok()).unwrap_or(0))
}

fn set_applied_seq(conn: &Connection, seq: u64) -> rusqlite::Result<()> {
    let mut stmt = conn.prepare_cached(
        "INSERT INTO meta(key, value) VALUES('log_applied_seq', ?1)
         ON CONFLICT(key) DO UPDATE SET value = excluded.value",
    )?;
    stmt.execute(params![seq.to_string()])?;
    Ok(())
}

fn sync_parent(path: &Path) {
    if let Some(dir) = path.parent() {
        if let Ok(f) = File::open(dir) {
            let _ = f.sync_all();
        }
    }
}

// Keep optional import local to helper.

fn checksum(data: &[u8]) -> u32 {
    let mut h: u32 = 0x811c_9dc5;
    for &b in data {
        h ^= b as u32;
        h = h.wrapping_mul(0x0100_0193);
    }
    h
}

/// Encode a framed record directly into `frame` (zero extra heap allocations).
fn encode_record_into(frame: &mut Vec<u8>, seq: u64, rec: &DecisionRecord) {
    let outcome = rec.outcome.as_str().as_bytes();
    let kind = rec.kind.as_bytes();
    let reason = rec.reason.as_bytes();
    let req = rec.request_id.as_bytes();
    let payload_len = 16 + 8 + outcome.len() + kind.len() + reason.len() + req.len();
    frame.reserve(HEADER_LEN + payload_len);
    let header_start = frame.len();
    frame.extend_from_slice(&MAGIC.to_le_bytes());
    frame.extend_from_slice(&(payload_len as u32).to_le_bytes());
    frame.extend_from_slice(&0u32.to_le_bytes()); // checksum placeholder
    frame.extend_from_slice(&seq.to_le_bytes());
    let payload_start = frame.len();
    frame.extend_from_slice(&rec.student_id.to_le_bytes());
    frame.extend_from_slice(&rec.section_id.to_le_bytes());
    for part in [outcome, kind, reason, req] {
        frame.extend_from_slice(&(part.len() as u16).to_le_bytes());
        frame.extend_from_slice(part);
    }
    let sum = checksum(&frame[payload_start..]);
    frame[header_start + 8..header_start + 12].copy_from_slice(&sum.to_le_bytes());
}

#[cfg(test)]
fn encode_record(seq: u64, rec: &DecisionRecord) -> Vec<u8> {
    let mut frame = Vec::new();
    encode_record_into(&mut frame, seq, rec);
    frame
}

fn decode_payload(payload: &[u8]) -> Option<DecisionRecord> {
    if payload.len() < 16 { return None; }
    let student_id = i64::from_le_bytes(payload[0..8].try_into().ok()?);
    let section_id = i64::from_le_bytes(payload[8..16].try_into().ok()?);
    let mut pos = 16;
    let mut parts: Vec<String> = Vec::with_capacity(4);
    for _ in 0..4 {
        if pos + 2 > payload.len() { return None; }
        let len = u16::from_le_bytes(payload[pos..pos + 2].try_into().ok()?) as usize;
        pos += 2;
        if pos + len > payload.len() { return None; }
        let s = std::str::from_utf8(&payload[pos..pos + len]).ok()?.to_string();
        pos += len;
        parts.push(s);
    }
    if pos != payload.len() { return None; }
    let outcome = match parts[0].as_str() {
        "granted" => FastOutcome::Granted,
        "already_enrolled" => FastOutcome::AlreadyEnrolled,
        "sold_out" => FastOutcome::SoldOut,
        "time_conflict" => FastOutcome::TimeConflict,
        "quota_exceeded" => FastOutcome::QuotaExceeded,
        "gpa_too_low" => FastOutcome::GpaTooLow,
        "not_in_plan" => FastOutcome::NotInPlan,
        "dropped" => FastOutcome::Dropped,
        "not_enrolled" => FastOutcome::NotEnrolled,
        _ => return None,
    };
    Some(DecisionRecord {
        student_id,
        section_id,
        request_id: parts[3].clone(),
        outcome,
        kind: parts[1].clone(),
        reason: parts[2].clone(),
    })
}

fn parse_frames(data: &[u8]) -> (Vec<(u64, DecisionRecord)>, usize, bool) {
    let mut out = Vec::new();
    let mut off = 0usize;
    let mut torn = false;
    while off + HEADER_LEN <= data.len() {
        let magic = u32::from_le_bytes(data[off..off + 4].try_into().unwrap());
        let len = u32::from_le_bytes(data[off + 4..off + 8].try_into().unwrap()) as usize;
        let sum = u32::from_le_bytes(data[off + 8..off + 12].try_into().unwrap());
        let seq = u64::from_le_bytes(data[off + 12..off + 20].try_into().unwrap());
        if magic != MAGIC || len > MAX_PAYLOAD || off + HEADER_LEN + len > data.len() {
            torn = true;
            break;
        }
        let payload = &data[off + HEADER_LEN..off + HEADER_LEN + len];
        if checksum(payload) != sum {
            torn = true;
            break;
        }
        let Some(rec) = decode_payload(payload) else {
            torn = true;
            break;
        };
        out.push((seq, rec));
        off += HEADER_LEN + len;
    }
    if off < data.len() { torn = true; }
    (out, off, torn)
}

fn read_log_records(path: &Path) -> Result<(Vec<(u64, DecisionRecord)>, u64), DurableError> {
    let mut data = Vec::new();
    match File::open(path) {
        Ok(mut f) => { f.read_to_end(&mut data)?; }
        Err(e) if e.kind() == io::ErrorKind::NotFound => {}
        Err(e) => return Err(e.into()),
    }
    let (recs, valid_end, torn) = parse_frames(&data);
    if torn {
        // Truncate torn tail so future appends start cleanly.
        let f = OpenOptions::new().write(true).open(path)?;
        f.set_len(valid_end as u64)?;
        f.sync_all()?;
    }
    let max_seq = recs.iter().map(|(seq, _)| *seq).max().unwrap_or(0);
    Ok((recs, max_seq))
}

fn apply_record(conn: &Connection, rec: &DecisionRecord) -> rusqlite::Result<()> {
    match rec.outcome {
        FastOutcome::Granted => {
            let n = {
                let mut stmt = conn.prepare_cached(
                    "UPDATE sections SET taken = taken + 1 WHERE id = ?1 AND taken < capacity",
                )?;
                stmt.execute(params![rec.section_id])?
            };
            if n != 1 {
                return Err(rusqlite::Error::StatementChangedRows(0));
            }
            {
                let mut stmt = conn.prepare_cached(
                    "INSERT INTO enrollments (student_id, section_id, kind, request_id)
                     VALUES (?1, ?2, ?3, ?4)",
                )?;
                stmt.execute(params![rec.student_id, rec.section_id, rec.kind, rec.request_id])?;
            }
            {
                let mut stmt = conn.prepare_cached(
                    "INSERT INTO decisions (student_id, section_id, outcome, reason)
                     VALUES (?1, ?2, 'granted', ?3)",
                )?;
                stmt.execute(params![rec.student_id, rec.section_id, rec.reason])?;
            }
        }
        FastOutcome::Dropped => {
            let n = {
                let mut stmt = conn.prepare_cached(
                    "DELETE FROM enrollments WHERE student_id = ?1 AND section_id = ?2",
                )?;
                stmt.execute(params![rec.student_id, rec.section_id])?
            };
            if n != 1 {
                return Err(rusqlite::Error::StatementChangedRows(0));
            }
            {
                let mut stmt = conn.prepare_cached(
                    "UPDATE sections SET taken = taken - 1 WHERE id = ?1 AND taken > 0",
                )?;
                stmt.execute(params![rec.section_id])?;
            }
            {
                let mut stmt = conn.prepare_cached(
                    "INSERT INTO decisions (student_id, section_id, outcome, reason)
                     VALUES (?1, ?2, 'dropped', ?3)",
                )?;
                stmt.execute(params![rec.student_id, rec.section_id, rec.reason])?;
            }
        }
        other => {
            let mut stmt = conn.prepare_cached(
                "INSERT INTO decisions (student_id, section_id, outcome, reason)
                 VALUES (?1, ?2, ?3, ?4)",
            )?;
            stmt.execute(params![rec.student_id, rec.section_id, other.as_str(), rec.reason])?;
        }
    }
    Ok(())
}

fn writer_loop(
    mut file: File,
    mut rx: tokio::sync::mpsc::Receiver<Job>,
    mut engine: Engine,
    mut next_seq: u64,
    mut committed_seq_init: u64,
    window: Duration,
    max_batch: usize,
    committed_seq: Arc<AtomicU64>,
    committed_bytes: Arc<AtomicU64>,
    wake: Arc<Condvar>,
    failed: Arc<AtomicBool>,
) {
    let _ = &mut committed_seq_init;
    let mut written_bytes: u64 = 0;
    loop {
        let first = if window.is_zero() {
            match rx.blocking_recv() { Some(j) => j, None => break }
        } else {
            loop {
                match rx.try_recv() {
                    Ok(j) => break j,
                    Err(tokio::sync::mpsc::error::TryRecvError::Disconnected) => return,
                    Err(tokio::sync::mpsc::error::TryRecvError::Empty) => {
                        thread::sleep(Duration::from_micros(100));
                    }
                }
            }
        };
        let mut jobs = Vec::with_capacity(max_batch.min(256));
        jobs.push(first);
        let deadline = if window.is_zero() { None } else { Some(Instant::now() + window) };
        while jobs.len() < max_batch {
            match rx.try_recv() {
                Ok(j) => jobs.push(j),
                Err(tokio::sync::mpsc::error::TryRecvError::Disconnected) => break,
                Err(tokio::sync::mpsc::error::TryRecvError::Empty) => {
                    let Some(dl) = deadline else { break };
                    let now = Instant::now();
                    if now >= dl { break; }
                    thread::sleep((dl - now).min(Duration::from_micros(200)));
                }
            }
        }

        let mut frames: Vec<u8> = Vec::new();
        let mut replies: Vec<(oneshot::Sender<Result<DecisionResult, DurableError>>, Result<DecisionResult, DurableError>)> = Vec::new();
        let mut reloads: Vec<(Db, oneshot::Sender<Result<(), DurableError>>)> = Vec::new();
        let mut last_seq = committed_seq.load(Ordering::Relaxed);

        for job in jobs {
            match job {
                Job::Enroll { student_id, section_id, request_id, reply } => {
                    let rec = engine.decide_enroll(student_id, section_id, &request_id);
                    let seq = next_seq;
                    next_seq += 1;
                    encode_record_into(&mut frames, seq, &rec);
                    last_seq = seq;
                    replies.push((reply, Ok(DecisionResult::from_record(rec, seq))));
                }
                Job::Drop { student_id, section_id, reply } => {
                    let rec = engine.decide_drop(student_id, section_id);
                    let seq = if rec.outcome != FastOutcome::NotEnrolled {
                        let s = next_seq;
                        next_seq += 1;
                        encode_record_into(&mut frames, s, &rec);
                        last_seq = s;
                        s
                    } else {
                        last_seq
                    };
                    replies.push((reply, Ok(DecisionResult::from_record(rec, seq))));
                }
                Job::Reload { db, reply } => {
                    reloads.push((db, reply));
                }
            }
        }

        if !frames.is_empty() {
            let res = file.write_all(&frames).and_then(|_| file.sync_data());
            if let Err(e) = res {
                failed.store(true, Ordering::Release);
                let err = || DurableError::Io(io::Error::new(e.kind(), e.to_string()));
                for (reply, _) in replies.drain(..) {
                    let _ = reply.send(Err(err()));
                }
                for (_, reply) in reloads.drain(..) {
                    let _ = reply.send(Err(err()));
                }
                continue;
            }
            written_bytes += frames.len() as u64;
            committed_bytes.store(written_bytes, Ordering::Release);
            committed_seq.store(last_seq, Ordering::Release);
            wake.notify_all();
        }

        for (reply, result) in replies {
            let _ = reply.send(result);
        }
        for (db, reply) in reloads {
            let loaded = {
                let conn = db.lock().unwrap();
                Engine::from_sqlite_snapshot(&conn)
                    .map_err(|e| DurableError::Io(io::Error::new(io::ErrorKind::Other, e)))
            };
            match loaded {
                Ok(e) => {
                    engine = e;
                    let _ = reply.send(Ok(()));
                }
                Err(e) => {
                    let _ = reply.send(Err(e));
                }
            }
        }
    }
    wake.notify_all();
}

fn apply_bulk_no_drop(tx: &Connection, records: &[(u64, DecisionRecord)]) -> rusqlite::Result<()> {
    if records.is_empty() {
        return Ok(());
    }
    let mut deltas: HashMap<i64, i64> = HashMap::new();
    for (_, rec) in records {
        if rec.outcome == FastOutcome::Granted {
            *deltas.entry(rec.section_id).or_insert(0) += 1;
        }
    }
    for (sec_id, delta) in deltas {
        let mut stmt = tx.prepare_cached(
            "UPDATE sections SET taken = taken + ?1
              WHERE id = ?2 AND taken + ?1 <= capacity",
        )?;
        let n = stmt.execute(params![delta, sec_id])?;
        if n != 1 {
            return Err(rusqlite::Error::StatementChangedRows(0));
        }
    }
    let grants: Vec<&DecisionRecord> = records
        .iter()
        .filter(|(_, r)| r.outcome == FastOutcome::Granted)
        .map(|(_, r)| r)
        .collect();
    for chunk in grants.chunks(512) {
        let mut sql = String::from(
            "INSERT INTO enrollments (student_id, section_id, kind, request_id) VALUES ",
        );
        let mut vals: Vec<Value> = Vec::with_capacity(chunk.len() * 4);
        for (i, rec) in chunk.iter().enumerate() {
            if i > 0 { sql.push(','); }
            sql.push_str("(?,?,?,?)");
            vals.push(Value::Integer(rec.student_id));
            vals.push(Value::Integer(rec.section_id));
            vals.push(Value::Text(rec.kind.clone()));
            vals.push(Value::Text(rec.request_id.clone()));
        }
        tx.execute(&sql, params_from_iter(vals))?;
    }
    for chunk in records.chunks(1024) {
        let mut sql = String::from(
            "INSERT INTO decisions (student_id, section_id, outcome, reason) VALUES ",
        );
        let mut vals: Vec<Value> = Vec::with_capacity(chunk.len() * 4);
        for (i, (_, rec)) in chunk.iter().enumerate() {
            if i > 0 { sql.push(','); }
            sql.push_str("(?,?,?,?)");
            vals.push(Value::Integer(rec.student_id));
            vals.push(Value::Integer(rec.section_id));
            vals.push(Value::Text(rec.outcome.as_str().to_string()));
            vals.push(Value::Text(rec.reason.clone()));
        }
        tx.execute(&sql, params_from_iter(vals))?;
    }
    Ok(())
}

fn apply_batch(conn: &mut Connection, records: &[(u64, DecisionRecord)]) -> rusqlite::Result<()> {
    let tx = conn.transaction_with_behavior(TransactionBehavior::Immediate)?;
    // Preserve exact ordering around `Dropped` events while keeping contiguous
    // non-drop runs on the aggregated bulk-insert fast path.
    let mut start = 0usize;
    for (i, (_, rec)) in records.iter().enumerate() {
        if rec.outcome == FastOutcome::Dropped {
            if start < i {
                apply_bulk_no_drop(&tx, &records[start..i])?;
            }
            apply_record(&tx, rec)?;
            start = i + 1;
        }
    }
    if start < records.len() {
        apply_bulk_no_drop(&tx, &records[start..])?;
    }
    let last = records.last().unwrap().0;
    set_applied_seq(&tx, last)?;
    tx.commit()?;
    Ok(())
}

fn applier_loop(
    db_path: &str,
    log_path: &Path,
    committed_bytes: Arc<AtomicU64>,
    wake: Arc<Condvar>,
    failed: Arc<AtomicBool>,
    flush_requested: Arc<AtomicBool>,
    applied_tx: watch::Sender<u64>,
) {
    let mut conn = match open_sqlite_conn(db_path, false) {
        Ok(c) => c,
        Err(e) => {
            tracing::error!("durable applier failed to open sqlite: {e}");
            failed.store(true, Ordering::Release);
            return;
        }
    };
    let mut file = match File::open(log_path) {
        Ok(f) => f,
        Err(e) => {
            tracing::error!("durable applier failed to open log: {e}");
            failed.store(true, Ordering::Release);
            return;
        }
    };
    let guard = Mutex::new(());
    let mut applied_bytes: u64 = 0;
    let mut pending: Vec<(u64, DecisionRecord)> = Vec::new();
    let mut first_pending: Option<Instant> = None;

    loop {
        let target = committed_bytes.load(Ordering::Acquire);
        if applied_bytes < target {
            let n = (target - applied_bytes) as usize;
            let mut buf = vec![0u8; n];
            if let Err(e) = file
                .seek(SeekFrom::Start(applied_bytes))
                .and_then(|_| file.read_exact(&mut buf))
            {
                tracing::error!("durable applier log read failed: {e}");
                failed.store(true, Ordering::Release);
                return;
            }
            let (records, consumed, torn) = parse_frames(&buf);
            if torn || consumed != n {
                tracing::error!("durable applier saw incomplete/corrupt committed frame");
                failed.store(true, Ordering::Release);
                return;
            }
            if first_pending.is_none() && !records.is_empty() {
                first_pending = Some(Instant::now());
            }
            pending.extend(records);
            applied_bytes = target;
        }
        let flush_now = flush_requested.swap(false, Ordering::AcqRel);
        if failed.load(Ordering::Acquire) {
            return;
        }
        let idle_due = first_pending
            .map(|t| t.elapsed() >= APPLY_IDLE_FLUSH)
            .unwrap_or(false);
        if !pending.is_empty()
            && (pending.len() >= APPLY_TARGET || flush_now || idle_due)
        {
            let last_seq = pending.last().unwrap().0;
            if let Err(e) = apply_batch(&mut conn, &pending) {
                tracing::error!("durable applier sqlite apply failed: {e}");
                failed.store(true, Ordering::Release);
                return;
            }
            let _ = applied_tx.send_replace(last_seq);
            pending.clear();
            first_pending = None;
            continue;
        }
        let g = guard.lock().unwrap();
        let _ = wake.wait_timeout(g, Duration::from_millis(50)).unwrap();
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn frame_roundtrip_and_torn_tail() {
        let rec = DecisionRecord {
            student_id: 7,
            section_id: 3,
            request_id: "7:3".into(),
            outcome: FastOutcome::Granted,
            kind: "required".into(),
            reason: "Enrolled successfully.".into(),
        };
        let f1 = encode_record(1, &rec);
        let f2 = encode_record(2, &rec);
        let mut data = f1.clone();
        data.extend_from_slice(&f2);
        let (recs, consumed, torn) = parse_frames(&data);
        assert_eq!(recs.len(), 2);
        assert_eq!(consumed, data.len());
        assert!(!torn);
        // Truncate the second frame mid-payload: first record survives, tail flagged torn.
        data.truncate(data.len() - 3);
        let (recs, consumed, torn) = parse_frames(&data);
        assert_eq!(recs.len(), 1);
        assert_eq!(consumed, f1.len());
        assert!(torn);
        // Corrupt a checksum byte: stops before that frame.
        let mut bad = f1.clone();
        bad[8] ^= 0xff;
        let (recs, consumed, torn) = parse_frames(&bad);
        assert!(recs.is_empty());
        assert_eq!(consumed, 0);
        assert!(torn);
    }

    #[test]
    fn startup_replays_unapplied_log_records() {
        let base = std::env::temp_dir().join(format!(
            "durable_replay_test_{}_{}",
            std::process::id(),
            std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos()
        ));
        let db_path = base.with_extension("db");
        let log_path = base.with_extension("fastlog");
        let db_path_s = db_path.to_str().unwrap().to_string();
        let log_path_s = log_path.to_str().unwrap().to_string();
        let db = crate::db::open(&db_path_s).unwrap();
        {
            let conn = db.lock().unwrap();
            conn.execute_batch(
                "INSERT INTO courses (code,title,credits) VALUES ('T101','Test',3);
                 INSERT INTO teachers (name) VALUES ('Prof');
                 INSERT INTO sections (course_id,teacher_id,capacity,location,day,period_lo,period_hi,week_lo,week_hi,week_mask)
                   VALUES (1,1,5,'R',0,1,1,1,16,65535);
                 INSERT INTO tags (name) VALUES ('TAG');
                 INSERT INTO tag_plan (tag_id,section_id,kind) VALUES (1,1,'required');
                 INSERT INTO users (username,pw_hash,role,display_name) VALUES ('u','x','student','U');
                 INSERT INTO students (user_id,student_no,gpa) VALUES (1,'N1',4.0);
                 INSERT INTO student_tags (student_id,tag_id) VALUES (1,1);",
            ).unwrap();
        }
        // Write one durable granted record to log; meta says applied_seq=0.
        let rec = DecisionRecord {
            student_id: 1,
            section_id: 1,
            request_id: "1:1".into(),
            outcome: FastOutcome::Granted,
            kind: "required".into(),
            reason: "Enrolled successfully.".into(),
        };
        std::fs::write(&log_path, encode_record(1, &rec)).unwrap();
        let store = DurableStore::open(&db_path_s, &log_path_s, &db).unwrap();
        assert_eq!(store.committed_seq(), 1);
        // Recovery applies the log record to SQLite and truncates the log.
        let conn = db.lock().unwrap();
        let taken: i64 = conn.query_row("SELECT taken FROM sections WHERE id=1", [], |r| r.get(0)).unwrap();
        let enr: i64 = conn.query_row("SELECT COUNT(*) FROM enrollments", [], |r| r.get(0)).unwrap();
        let dec: i64 = conn.query_row("SELECT COUNT(*) FROM decisions", [], |r| r.get(0)).unwrap();
        assert_eq!((taken, enr, dec), (1, 1, 1));
        assert!(crate::db::check_invariant(&conn).unwrap().is_empty());
        drop(conn);
        let _ = std::fs::remove_file(db_path_s);
        let _ = std::fs::remove_file(format!("{}-wal", db_path.display()));
        let _ = std::fs::remove_file(format!("{}-shm", db_path.display()));
        let _ = std::fs::remove_file(log_path_s);
    }
}
