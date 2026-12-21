//! Parallel sharded in-memory enrollment engine with adaptive batch WAL.
//! NOTE: this module is a standalone in-memory prototype/microbenchmark. The
//! HTTP server no longer uses it for `/engine/*`: those routes now share the
//! durable SQLite group-commit writer (`db::EnrollWriter`) so all acknowledged
//! operations survive process crash and power loss.
//!
//!
//! Eliminates the single global SQLite `Mutex<Connection>` bottleneck by
//! separating the three concerns from `design/DESIGN.md`:
//!   1. Seat mutual exclusion: striped, 128-byte cache-line-aligned `AtomicU32`
//!      counters with victim rescan across stripes (lock-free).
//!   2. Per-student serializability: `student_id` sharded across 256 independent
//!      mutexes (different students never contend).
//!   3. Durability off the hot path: 32-byte binary records buffered into RAM
//!      across 16 sharded append buffers; a single background writer swaps the
//!      buffers and issues ONE large sequential `write_all()` + `sync_data()`
//!      when either the batch reaches 1 MiB (32,768 records), request intensity
//!      dwindles (idle 5 ms), or max wait (50 ms) elapses.

use std::collections::HashMap;
use std::hash::{BuildHasherDefault, Hasher};
use std::fs::OpenOptions;
use std::io::{self, Write};
use std::path::Path;
use std::sync::atomic::{AtomicBool, AtomicU32, AtomicU64, Ordering};
use std::sync::{Arc, Mutex};
use std::thread::{self, JoinHandle};
use std::time::{Duration, Instant};

use rusqlite::Connection;
use serde::Serialize;

const NUM_SHARDS: usize = 256; // power of two
const WAL_SHARDS: usize = 64; // power of two
const SEAT_STRIPES: usize = 8;
pub const WAL_RECORD_SIZE: usize = 32;
const WAL_MAGIC: u8 = 0xC5;

/// Fast non-cryptographic integer hasher for internal id-keyed maps.
#[derive(Default)]
struct FxHasher {
    hash: u64,
}
impl FxHasher {
    #[inline]
    fn add(&mut self, word: u64) {
        self.hash = (self.hash.rotate_left(5) ^ word).wrapping_mul(0x517c_c1b7_2722_0a95);
    }
}
impl Hasher for FxHasher {
    #[inline]
    fn finish(&self) -> u64 { self.hash }
    #[inline]
    fn write(&mut self, bytes: &[u8]) {
        let mut chunks = bytes.chunks_exact(8);
        for c in &mut chunks {
            self.add(u64::from_le_bytes(c.try_into().unwrap()));
        }
        let rem = chunks.remainder();
        if !rem.is_empty() {
            let mut buf = [0u8; 8];
            buf[..rem.len()].copy_from_slice(rem);
            self.add(u64::from_le_bytes(buf));
        }
    }
    #[inline] fn write_u8(&mut self, i: u8) { self.add(i as u64); }
    #[inline] fn write_u32(&mut self, i: u32) { self.add(i as u64); }
    #[inline] fn write_u64(&mut self, i: u64) { self.add(i); }
    #[inline] fn write_i64(&mut self, i: i64) { self.add(i as u64); }
    #[inline] fn write_usize(&mut self, i: usize) { self.add(i as u64); }
}
type FastMap<K, V> = HashMap<K, V, BuildHasherDefault<FxHasher>>;

#[repr(align(128))]
struct PaddedMutex<T>(Mutex<T>);
impl<T> PaddedMutex<T> {
    #[inline] fn new(v: T) -> Self { Self(Mutex::new(v)) }
    #[inline] fn lock(&self) -> std::sync::MutexGuard<'_, T> { self.0.lock().unwrap() }
}

struct WalShard {
    bytes: Vec<u8>,
    next_id: u64,
}

#[repr(align(128))]
struct StatsShard {
    granted: AtomicU64,
    sold_out: AtomicU64,
    dropped: AtomicU64,
}
const STAT_SHARDS: usize = 32;

#[repr(align(128))]
struct Stripe {
    count: AtomicU32,
}

pub struct StripedSection {
    stripes: Box<[Stripe]>,
    pub capacity: u32,
}

impl StripedSection {
    pub fn new(capacity: u32, num_stripes: usize) -> Self {
        let k = num_stripes.max(1);
        let base = capacity / k as u32;
        let rem = capacity % k as u32;
        let stripes: Vec<Stripe> = (0..k)
            .map(|i| Stripe {
                count: AtomicU32::new(base + if (i as u32) < rem { 1 } else { 0 }),
            })
            .collect();
        Self {
            stripes: stripes.into_boxed_slice(),
            capacity,
        }
    }

    #[inline]
    pub fn try_acquire(&self, hint: usize) -> bool {
        let k = self.stripes.len();
        let start = hint % k;
        for off in 0..k {
            let s = &self.stripes[(start + off) % k];
            let mut cur = s.count.load(Ordering::Relaxed);
            while cur > 0 {
                match s.count.compare_exchange_weak(
                    cur,
                    cur - 1,
                    Ordering::AcqRel,
                    Ordering::Relaxed,
                ) {
                    Ok(_) => return true,
                    Err(actual) => cur = actual,
                }
            }
        }
        false
    }

    #[inline]
    pub fn release(&self, hint: usize) {
        let k = self.stripes.len();
        self.stripes[hint % k].count.fetch_add(1, Ordering::Release);
    }

    pub fn remaining(&self) -> u32 {
        self.stripes.iter().map(|s| s.count.load(Ordering::Relaxed)).sum()
    }

    pub fn taken(&self) -> u32 {
        self.capacity.saturating_sub(self.remaining())
    }
}

struct SectionSlot {
    #[allow(dead_code)]
    section_id: i64,
    code: String,
    day: u8,
    period_lo: u8,
    period_hi: u8,
    week_mask: u64,
    seats: StripedSection,
}

#[derive(Clone, Copy)]
struct PlanRule {
    is_required: bool,
    min_gpa_x100: u16,
}

#[derive(Clone, Copy)]
struct HeldSlot {
    section_idx: u32,
    day: u8,
    period_lo: u8,
    period_hi: u8,
    is_elective: bool,
    week_mask: u64,
}

struct StudentState {
    gpa_x100: u16,
    elective_quota: u16,
    electives_used: u16,
    /// Tag IDs sorted? Typically 1-3 tags; inline small search is fastest.
    tag_ids: Vec<i64>,
    held: Vec<HeldSlot>,
}

/// Fast outcome enum matching `db::Outcome` semantics.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FastOutcome {
    Granted,
    AlreadyEnrolled,
    SoldOut,
    TimeConflict,
    QuotaExceeded,
    GpaTooLow,
    NotInPlan,
    Dropped,
    NotEnrolled,
}

impl FastOutcome {
    #[inline]
    pub fn as_str(&self) -> &'static str {
        match self {
            FastOutcome::Granted => "granted",
            FastOutcome::AlreadyEnrolled => "already_enrolled",
            FastOutcome::SoldOut => "sold_out",
            FastOutcome::TimeConflict => "time_conflict",
            FastOutcome::QuotaExceeded => "quota_exceeded",
            FastOutcome::GpaTooLow => "gpa_too_low",
            FastOutcome::NotInPlan => "not_in_plan",
            FastOutcome::Dropped => "dropped",
            FastOutcome::NotEnrolled => "not_enrolled",
        }
    }
}

#[inline]
fn encode_wal_record(kind: u8, req_id: u64, student_id: u64, section_id: u64) -> [u8; WAL_RECORD_SIZE] {
    let mut buf = [0u8; WAL_RECORD_SIZE];
    buf[0] = WAL_MAGIC;
    buf[1] = kind;
    buf[8..16].copy_from_slice(&req_id.to_le_bytes());
    buf[16..24].copy_from_slice(&student_id.to_le_bytes());
    buf[24..32].copy_from_slice(&section_id.to_le_bytes());
    // Fast FNV-1a 32-bit checksum for torn-write detection on the hot path.
    let mut h: u32 = 0x811c_9dc5;
    for &b in &buf[8..32] {
        h ^= b as u32;
        h = h.wrapping_mul(0x0100_0193);
    }
    h ^= ((kind as u32) << 24) ^ (WAL_MAGIC as u32);
    buf[4..8].copy_from_slice(&h.to_le_bytes());
    buf
}

/// Adaptive batching binary WAL writer.
///
/// Buffers 32-byte records in 16 sharded RAM `Vec<u8>`s so concurrent cores
/// rarely contend on a buffer lock. One background writer swaps all shard
/// buffers into a single contiguous buffer and issues ONE sequential
/// `write_all()` + `sync_data()` when:
///   - pending bytes >= 1 MiB (32,768 enrollments), OR
///   - request intensity dwindles (no new bytes for `idle_flush`), OR
///   - `max_wait` elapses since the first buffered record.
pub struct BatchWal {
    shards: Arc<Box<[PaddedMutex<WalShard>]>>,
    flushed_events: Arc<AtomicU64>,
    flushed_batches: Arc<AtomicU64>,
    flushed_bytes: Arc<AtomicU64>,
    write_syscalls: Arc<AtomicU64>,
    failed: Arc<AtomicBool>,
    stop: Arc<AtomicBool>,
    handle: Option<JoinHandle<()>>,
}

impl BatchWal {
    pub fn open(path: impl AsRef<Path>) -> io::Result<Self> {
        let mut file = OpenOptions::new().create(true).append(true).open(path)?;
        let shards: Arc<Box<[PaddedMutex<WalShard>]>> = Arc::new(
            (0..WAL_SHARDS)
                .map(|_| PaddedMutex::new(WalShard {
                    bytes: Vec::with_capacity(64 * 1024),
                    next_id: 1,
                }))
                .collect::<Vec<_>>()
                .into_boxed_slice(),
        );
        let flushed_events = Arc::new(AtomicU64::new(0));
        let flushed_batches = Arc::new(AtomicU64::new(0));
        let flushed_bytes = Arc::new(AtomicU64::new(0));
        let write_syscalls = Arc::new(AtomicU64::new(0));
        let failed = Arc::new(AtomicBool::new(false));
        let stop = Arc::new(AtomicBool::new(false));

        let max_batch_bytes: usize = 1024 * 1024; // 1 MiB = 32,768 records
        let idle_flush = Duration::from_millis(5);
        let max_wait = Duration::from_millis(50);

        let ws = shards.clone();
        let w_ev = flushed_events.clone();
        let w_ba = flushed_batches.clone();
        let w_by = flushed_bytes.clone();
        let w_sc = write_syscalls.clone();
        let w_fail = failed.clone();
        let w_stop = stop.clone();

        let handle = thread::Builder::new()
            .name("engine-wal".into())
            .spawn(move || {
                let mut out = Vec::with_capacity(max_batch_bytes + 65536);
                let mut tmp = Vec::with_capacity(65536);
                let mut first_pending: Option<Instant> = None;
                let mut last_size = 0usize;
                let mut last_growth = Instant::now();

                loop {
                    let stopping = w_stop.load(Ordering::Acquire);
                    let mut pending_bytes = 0usize;
                    for s in ws.iter() {
                        pending_bytes += s.lock().bytes.len();
                    }

                    if pending_bytes > 0 {
                        let now = Instant::now();
                        if first_pending.is_none() {
                            first_pending = Some(now);
                            last_size = pending_bytes;
                            last_growth = now;
                        } else if pending_bytes > last_size {
                            last_size = pending_bytes;
                            last_growth = now;
                        }

                        let should_flush = stopping
                            || pending_bytes >= max_batch_bytes
                            || now.duration_since(last_growth) >= idle_flush
                            || now.duration_since(first_pending.unwrap()) >= max_wait;

                        if should_flush {
                            out.clear();
                            for s in ws.iter() {
                                let mut guard = s.lock();
                                if !guard.bytes.is_empty() {
                                    std::mem::swap(&mut guard.bytes, &mut tmp);
                                    drop(guard);
                                    out.extend_from_slice(&tmp);
                                    tmp.clear();
                                }
                            }
                            if !out.is_empty() {
                                let bytes = out.len() as u64;
                                let events = bytes / WAL_RECORD_SIZE as u64;
                                if file.write_all(&out).and_then(|_| file.sync_data()).is_err() {
                                    w_fail.store(true, Ordering::Release);
                                    return;
                                }
                                w_ev.fetch_add(events, Ordering::Relaxed);
                                w_ba.fetch_add(1, Ordering::Relaxed);
                                w_by.fetch_add(bytes, Ordering::Relaxed);
                                w_sc.fetch_add(1, Ordering::Relaxed);
                            }
                            first_pending = None;
                            last_size = 0;
                        }
                    }

                    if stopping {
                        break;
                    }
                    thread::sleep(Duration::from_millis(1));
                }
            })?;

        Ok(Self {
            shards,
            flushed_events,
            flushed_batches,
            flushed_bytes,
            write_syscalls,
            failed,
            stop,
            handle: Some(handle),
        })
    }

    #[inline]
    pub fn append(&self, kind: u8, student_id: u64, section_id: u64) -> bool {
        if self.failed.load(Ordering::Acquire) {
            return false;
        }
        let shard = (student_id as usize) & (WAL_SHARDS - 1);
        let mut guard = self.shards[shard].lock();
        let req_id = ((shard as u64) << 56) | guard.next_id;
        guard.next_id = guard.next_id.wrapping_add(1) & ((1u64 << 56) - 1);
        let rec = encode_wal_record(kind, req_id, student_id, section_id);
        guard.bytes.extend_from_slice(&rec);
        true
    }

    pub fn stats(&self) -> (u64, u64, u64, u64, bool) {
        (
            self.flushed_events.load(Ordering::Relaxed),
            self.flushed_batches.load(Ordering::Relaxed),
            self.flushed_bytes.load(Ordering::Relaxed),
            self.write_syscalls.load(Ordering::Relaxed),
            self.failed.load(Ordering::Acquire),
        )
    }

    pub fn flush_and_stop(&mut self) {
        self.stop.store(true, Ordering::Release);
        if let Some(h) = self.handle.take() {
            let _ = h.join();
        }
    }
}

impl Drop for BatchWal {
    fn drop(&mut self) {
        self.flush_and_stop();
    }
}

#[derive(Debug, Serialize)]
pub struct EngineStats {
    pub students_loaded: usize,
    pub sections_loaded: usize,
    pub total_capacity: u64,
    pub total_taken: u64,
    pub total_granted: u64,
    pub total_sold_out: u64,
    pub total_dropped: u64,
    pub invariant_ok: bool,
    pub wal_flushed_events: u64,
    pub wal_flushed_batches: u64,
    pub wal_flushed_bytes: u64,
    pub wal_write_syscalls: u64,
    pub wal_failed: bool,
}

#[derive(Debug, Clone)]
pub struct DecisionRecord {
    pub student_id: i64,
    pub section_id: i64,
    pub request_id: String,
    pub outcome: FastOutcome,
    pub kind: String,
    pub reason: String,
}

pub struct Engine {
    sections: Box<[SectionSlot]>,
    section_idx_by_id: FastMap<i64, u32>,
    /// Per-(tag_id, section_idx) plan rule. Immutable after startup.
    plan_rules: FastMap<(i64, u32), PlanRule>,
    /// 256 independent shards keyed by `student_id & (NUM_SHARDS - 1)`.
    shards: Box<[PaddedMutex<FastMap<i64, StudentState>>]>,
    wal: Option<BatchWal>,
    stats: Box<[StatsShard]>,
    students_loaded: usize,
}

impl Engine {
    /// Build an in-memory snapshot from SQLite and attach a binary batch WAL.
    pub fn from_sqlite(conn: &Connection, wal_path: impl AsRef<Path>) -> io::Result<Self> {
        Self::from_sqlite_impl(conn, Some(wal_path.as_ref()))
    }

    /// Build an in-memory snapshot without the legacy write-only batch WAL.
    /// Used by the durable log-backed app path.
    pub fn from_sqlite_snapshot(conn: &Connection) -> io::Result<Self> {
        Self::from_sqlite_impl(conn, None)
    }

    fn from_sqlite_impl(conn: &Connection, wal_path: Option<&Path>) -> io::Result<Self> {
        let mut sec_stmt = conn
            .prepare(
                "SELECT sec.id, sec.capacity, sec.taken, sec.day, sec.period_lo,
                        sec.period_hi, sec.week_mask, c.code
                   FROM sections sec JOIN courses c ON c.id = sec.course_id
                  ORDER BY sec.id",
            )
            .map_err(|e| io::Error::new(io::ErrorKind::Other, e))?;
        let mut sections = Vec::new();
        let mut section_idx_by_id: FastMap<i64, u32> = FastMap::default();
        let sec_rows = sec_stmt
            .query_map([], |r| {
                Ok((
                    r.get::<_, i64>(0)?,
                    r.get::<_, i64>(1)?,
                    r.get::<_, i64>(2)?,
                    r.get::<_, u8>(3)?,
                    r.get::<_, u8>(4)?,
                    r.get::<_, u8>(5)?,
                    r.get::<_, i64>(6)? as u64,
                    r.get::<_, String>(7)?,
                ))
            })
            .map_err(|e| io::Error::new(io::ErrorKind::Other, e))?;
        for row in sec_rows {
            let (id, cap, taken, day, plo, phi, mask, code) =
                row.map_err(|e| io::Error::new(io::ErrorKind::Other, e))?;
            let idx = sections.len() as u32;
            let remaining = (cap - taken).max(0) as u32;
            let seats = StripedSection::new(cap.max(0) as u32, SEAT_STRIPES);
            // Adjust initial remaining seats if DB already had enrollments.
            let already_taken = taken.max(0) as u32;
            let mut deducted = 0u32;
            while deducted < already_taken && seats.try_acquire(deducted as usize) {
                deducted += 1;
            }
            debug_assert_eq!(seats.remaining(), remaining);
            section_idx_by_id.insert(id, idx);
            sections.push(SectionSlot {
                section_id: id,
                code,
                day,
                period_lo: plo,
                period_hi: phi,
                week_mask: mask,
                seats,
            });
        }

        // Load tag_plan rules and per-tag elective quotas.
        let mut plan_rules: FastMap<(i64, u32), PlanRule> = FastMap::default();
        let mut tag_quota: HashMap<i64, u16> = HashMap::new();
        let mut tp_stmt = conn
            .prepare("SELECT tag_id, section_id, kind, quota, min_gpa FROM tag_plan")
            .map_err(|e| io::Error::new(io::ErrorKind::Other, e))?;
        let tp_rows = tp_stmt
            .query_map([], |r| {
                Ok((
                    r.get::<_, i64>(0)?,
                    r.get::<_, i64>(1)?,
                    r.get::<_, String>(2)?,
                    r.get::<_, i64>(3)?,
                    r.get::<_, f64>(4)?,
                ))
            })
            .map_err(|e| io::Error::new(io::ErrorKind::Other, e))?;
        for row in tp_rows {
            let (tag_id, sec_id, kind, quota, min_gpa) =
                row.map_err(|e| io::Error::new(io::ErrorKind::Other, e))?;
            if let Some(&idx) = section_idx_by_id.get(&sec_id) {
                let is_required = kind == "required";
                plan_rules.insert(
                    (tag_id, idx),
                    PlanRule {
                        is_required,
                        min_gpa_x100: (min_gpa * 100.0).round() as u16,
                    },
                );
                if !is_required && quota > 0 {
                    let entry = tag_quota.entry(tag_id).or_insert(0);
                    *entry = (*entry).max(quota.min(u16::MAX as i64) as u16);
                }
            }
        }

        // Load students into 256 shards.
        let mut shard_maps: Vec<FastMap<i64, StudentState>> =
            (0..NUM_SHARDS).map(|_| FastMap::default()).collect();
        let mut students_loaded = 0usize;
        {
            let mut s_stmt = conn
                .prepare("SELECT id, gpa FROM students")
                .map_err(|e| io::Error::new(io::ErrorKind::Other, e))?;
            let rows = s_stmt
                .query_map([], |r| Ok((r.get::<_, i64>(0)?, r.get::<_, f64>(1)?)))
                .map_err(|e| io::Error::new(io::ErrorKind::Other, e))?;
            for row in rows {
                let (sid, gpa) = row.map_err(|e| io::Error::new(io::ErrorKind::Other, e))?;
                let shard = (sid as usize) & (NUM_SHARDS - 1);
                shard_maps[shard].insert(
                    sid,
                    StudentState {
                        gpa_x100: (gpa * 100.0).round() as u16,
                        elective_quota: 0,
                        electives_used: 0,
                        tag_ids: Vec::with_capacity(1),
                        held: Vec::new(),
                    },
                );
                students_loaded += 1;
            }
        }

        // Load student_tags.
        {
            let mut st_stmt = conn
                .prepare("SELECT student_id, tag_id FROM student_tags")
                .map_err(|e| io::Error::new(io::ErrorKind::Other, e))?;
            let rows = st_stmt
                .query_map([], |r| Ok((r.get::<_, i64>(0)?, r.get::<_, i64>(1)?)))
                .map_err(|e| io::Error::new(io::ErrorKind::Other, e))?;
            for row in rows {
                let (sid, tid) = row.map_err(|e| io::Error::new(io::ErrorKind::Other, e))?;
                let shard = (sid as usize) & (NUM_SHARDS - 1);
                if let Some(st) = shard_maps[shard].get_mut(&sid) {
                    st.tag_ids.push(tid);
                    let q = tag_quota.get(&tid).copied().unwrap_or(0);
                    if q > st.elective_quota {
                        st.elective_quota = q;
                    }
                }
            }
        }

        // Load existing enrollments.
        {
            let mut e_stmt = conn
                .prepare("SELECT student_id, section_id, kind FROM enrollments")
                .map_err(|e| io::Error::new(io::ErrorKind::Other, e))?;
            let rows = e_stmt
                .query_map([], |r| {
                    Ok((
                        r.get::<_, i64>(0)?,
                        r.get::<_, i64>(1)?,
                        r.get::<_, String>(2)?,
                    ))
                })
                .map_err(|e| io::Error::new(io::ErrorKind::Other, e))?;
            for row in rows {
                let (sid, sec_id, kind) = row.map_err(|e| io::Error::new(io::ErrorKind::Other, e))?;
                if let Some(&idx) = section_idx_by_id.get(&sec_id) {
                    let sec = &sections[idx as usize];
                    let shard = (sid as usize) & (NUM_SHARDS - 1);
                    if let Some(st) = shard_maps[shard].get_mut(&sid) {
                        let is_elective = kind == "elective";
                        if is_elective {
                            st.electives_used += 1;
                        }
                        st.held.push(HeldSlot {
                            section_idx: idx,
                            day: sec.day,
                            period_lo: sec.period_lo,
                            period_hi: sec.period_hi,
                            is_elective,
                            week_mask: sec.week_mask,
                        });
                    }
                }
            }
        }

        let wal = match wal_path {
            Some(p) => Some(BatchWal::open(p)?),
            None => None,
        };
        let shards = shard_maps
            .into_iter()
            .map(PaddedMutex::new)
            .collect::<Vec<_>>()
            .into_boxed_slice();
        let stats = (0..STAT_SHARDS)
            .map(|_| StatsShard {
                granted: AtomicU64::new(0),
                sold_out: AtomicU64::new(0),
                dropped: AtomicU64::new(0),
            })
            .collect::<Vec<_>>()
            .into_boxed_slice();

        Ok(Self {
            sections: sections.into_boxed_slice(),
            section_idx_by_id,
            plan_rules,
            shards,
            wal,
            stats,
            students_loaded,
        })
    }

    #[inline]
    pub fn try_enroll(&self, student_id: i64, section_id: i64) -> FastOutcome {
        let Some(&sec_idx) = self.section_idx_by_id.get(&section_id) else {
            return FastOutcome::NotInPlan;
        };
        let sec = &self.sections[sec_idx as usize];

        let shard_idx = (student_id as usize) & (NUM_SHARDS - 1);
        let mut shard = self.shards[shard_idx].lock();
        let Some(st) = shard.get_mut(&student_id) else {
            return FastOutcome::NotInPlan;
        };

        // 1. Plan authorization across student's tags (`required` wins over `elective`).
        let mut found_rule: Option<PlanRule> = None;
        for &tid in &st.tag_ids {
            if let Some(&rule) = self.plan_rules.get(&(tid, sec_idx)) {
                found_rule = match found_rule {
                    None => Some(rule),
                    Some(prev) => {
                        if rule.is_required && !prev.is_required {
                            Some(rule)
                        } else if rule.is_required == prev.is_required {
                            Some(PlanRule {
                                is_required: rule.is_required,
                                min_gpa_x100: prev.min_gpa_x100.min(rule.min_gpa_x100),
                            })
                        } else {
                            Some(prev)
                        }
                    }
                };
            }
        }
        let Some(rule) = found_rule else {
            return FastOutcome::NotInPlan;
        };

        // 2. Already enrolled? (idempotent retry)
        if st.held.iter().any(|h| h.section_idx == sec_idx) {
            return FastOutcome::AlreadyEnrolled;
        }

        // 3. GPA gate (electives only).
        let is_elective = !rule.is_required;
        if is_elective && rule.min_gpa_x100 > 0 && st.gpa_x100 < rule.min_gpa_x100 {
            return FastOutcome::GpaTooLow;
        }

        // 4. Elective quota.
        if is_elective && st.elective_quota > 0 && st.electives_used >= st.elective_quota {
            return FastOutcome::QuotaExceeded;
        }

        // 5. Timetable conflict check (single u64 AND per held slot).
        if st.held.iter().any(|h| {
            h.day == sec.day
                && sec.period_lo <= h.period_hi
                && h.period_lo <= sec.period_hi
                && (sec.week_mask & h.week_mask) != 0
        }) {
            return FastOutcome::TimeConflict;
        }

        // 6. Linearization point: lock-free CAS on striped atomic seat counter.
        if !sec.seats.try_acquire(student_id as usize) {
            self.stats[(student_id as usize) & (STAT_SHARDS - 1)]
                .sold_out.fetch_add(1, Ordering::Relaxed);
            return FastOutcome::SoldOut;
        }

        // 7. Commit in-memory student state and drop shard lock.
        st.held.push(HeldSlot {
            section_idx: sec_idx,
            day: sec.day,
            period_lo: sec.period_lo,
            period_hi: sec.period_hi,
            is_elective,
            week_mask: sec.week_mask,
        });
        if is_elective {
            st.electives_used += 1;
        }
        drop(shard);

        // 8. Buffer 32-byte record in RAM WAL (standalone benchmark mode only).
        if let Some(wal) = &self.wal {
            let _ = wal.append(1, student_id as u64, section_id as u64);
        }
        self.stats[(student_id as usize) & (STAT_SHARDS - 1)]
            .granted.fetch_add(1, Ordering::Relaxed);
        FastOutcome::Granted
    }

    #[inline]
    pub fn drop_enrollment(&self, student_id: i64, section_id: i64) -> FastOutcome {
        let Some(&sec_idx) = self.section_idx_by_id.get(&section_id) else {
            return FastOutcome::NotEnrolled;
        };
        let sec = &self.sections[sec_idx as usize];

        let shard_idx = (student_id as usize) & (NUM_SHARDS - 1);
        let mut shard = self.shards[shard_idx].lock();
        let Some(st) = shard.get_mut(&student_id) else {
            return FastOutcome::NotEnrolled;
        };

        let Some(pos) = st.held.iter().position(|h| h.section_idx == sec_idx) else {
            return FastOutcome::NotEnrolled;
        };
        let removed = st.held.swap_remove(pos);
        if removed.is_elective && st.electives_used > 0 {
            st.electives_used -= 1;
        }
        drop(shard);

        sec.seats.release(student_id as usize);
        if let Some(wal) = &self.wal {
            let _ = wal.append(2, student_id as u64, section_id as u64);
        }
        self.stats[(student_id as usize) & (STAT_SHARDS - 1)]
            .dropped.fetch_add(1, Ordering::Relaxed);
        FastOutcome::Dropped
    }

    /// Decide and apply an enrollment on this engine without writing the
    /// legacy batch WAL. The caller is responsible for durably appending the
    /// returned `DecisionRecord` before acknowledging the request.
    #[inline]
    pub fn decide_enroll(&self, student_id: i64, section_id: i64, request_id: &str) -> DecisionRecord {
        let mk = |outcome: FastOutcome, kind: &str, reason: String| DecisionRecord {
            student_id,
            section_id,
            request_id: request_id.to_string(),
            outcome,
            kind: kind.to_string(),
            reason,
        };
        let Some(&sec_idx) = self.section_idx_by_id.get(&section_id) else {
            return mk(FastOutcome::NotInPlan, "", "That section is not part of your course plan.".into());
        };
        let sec = &self.sections[sec_idx as usize];
        let shard_idx = (student_id as usize) & (NUM_SHARDS - 1);
        let mut shard = self.shards[shard_idx].lock();
        let Some(st) = shard.get_mut(&student_id) else {
            return mk(FastOutcome::NotInPlan, "", "That section is not part of your course plan.".into());
        };
        let mut found_rule: Option<PlanRule> = None;
        for &tid in &st.tag_ids {
            if let Some(&rule) = self.plan_rules.get(&(tid, sec_idx)) {
                found_rule = match found_rule {
                    None => Some(rule),
                    Some(prev) => {
                        if rule.is_required && !prev.is_required {
                            Some(rule)
                        } else if rule.is_required == prev.is_required {
                            Some(PlanRule {
                                is_required: rule.is_required,
                                min_gpa_x100: prev.min_gpa_x100.min(rule.min_gpa_x100),
                            })
                        } else {
                            Some(prev)
                        }
                    }
                };
            }
        }
        let Some(rule) = found_rule else {
            return mk(FastOutcome::NotInPlan, "", "That section is not part of your course plan.".into());
        };
        let kind = if rule.is_required { "required" } else { "elective" };
        if st.held.iter().any(|h| h.section_idx == sec_idx) {
            return mk(FastOutcome::AlreadyEnrolled, kind, "You are already enrolled in this section.".into());
        }
        let is_elective = !rule.is_required;
        if is_elective && rule.min_gpa_x100 > 0 && st.gpa_x100 < rule.min_gpa_x100 {
            let required = rule.min_gpa_x100 as f64 / 100.0;
            let actual = st.gpa_x100 as f64 / 100.0;
            return mk(
                FastOutcome::GpaTooLow,
                kind,
                format!("This elective requires a GPA of {:.2}; yours is {:.2}.", required, actual),
            );
        }
        if is_elective && st.elective_quota > 0 && st.electives_used >= st.elective_quota {
            return mk(
                FastOutcome::QuotaExceeded,
                kind,
                format!("You have already used all {} elective slots.", st.elective_quota),
            );
        }
        if let Some(h) = st.held.iter().find(|h| {
            h.day == sec.day
                && sec.period_lo <= h.period_hi
                && h.period_lo <= sec.period_hi
                && (sec.week_mask & h.week_mask) != 0
        }) {
            let with_code = self.sections[h.section_idx as usize].code.clone();
            return mk(
                FastOutcome::TimeConflict,
                kind,
                format!("This clashes with {} on your timetable.", with_code),
            );
        }
        if !sec.seats.try_acquire(student_id as usize) {
            self.stats[(student_id as usize) & (STAT_SHARDS - 1)]
                .sold_out.fetch_add(1, Ordering::Relaxed);
            return mk(FastOutcome::SoldOut, kind, "No seats remaining in this section.".into());
        }
        st.held.push(HeldSlot {
            section_idx: sec_idx,
            day: sec.day,
            period_lo: sec.period_lo,
            period_hi: sec.period_hi,
            is_elective,
            week_mask: sec.week_mask,
        });
        if is_elective {
            st.electives_used += 1;
        }
        drop(shard);
        self.stats[(student_id as usize) & (STAT_SHARDS - 1)]
            .granted.fetch_add(1, Ordering::Relaxed);
        mk(FastOutcome::Granted, kind, "Enrolled successfully.".into())
    }

    /// Decide and apply a drop for the durable log path. Not-enrolled is a
    /// no-op that the caller should not append as a decision record.
    #[inline]
    pub fn decide_drop(&self, student_id: i64, section_id: i64) -> DecisionRecord {
        let mk = |outcome: FastOutcome, reason: String| DecisionRecord {
            student_id,
            section_id,
            request_id: String::new(),
            outcome,
            kind: String::new(),
            reason,
        };
        let Some(&sec_idx) = self.section_idx_by_id.get(&section_id) else {
            return mk(FastOutcome::NotEnrolled, String::new());
        };
        let sec = &self.sections[sec_idx as usize];
        let shard_idx = (student_id as usize) & (NUM_SHARDS - 1);
        let mut shard = self.shards[shard_idx].lock();
        let Some(st) = shard.get_mut(&student_id) else {
            return mk(FastOutcome::NotEnrolled, String::new());
        };
        let Some(pos) = st.held.iter().position(|h| h.section_idx == sec_idx) else {
            return mk(FastOutcome::NotEnrolled, String::new());
        };
        let removed = st.held.swap_remove(pos);
        if removed.is_elective && st.electives_used > 0 {
            st.electives_used -= 1;
        }
        drop(shard);
        sec.seats.release(student_id as usize);
        self.stats[(student_id as usize) & (STAT_SHARDS - 1)]
            .dropped.fetch_add(1, Ordering::Relaxed);
        mk(FastOutcome::Dropped, "Dropped by student; seat returned.".into())
    }

    pub fn stats(&self) -> EngineStats {
        let mut total_capacity = 0u64;
        let mut total_taken = 0u64;
        let mut invariant_ok = true;
        for sec in self.sections.iter() {
            let cap = sec.seats.capacity as u64;
            let rem = sec.seats.remaining() as u64;
            if rem > cap {
                invariant_ok = false;
            }
            total_capacity += cap;
            total_taken += cap.saturating_sub(rem);
        }
        let (wev, wba, wby, wsc, wfail) = match &self.wal {
            Some(w) => w.stats(),
            None => (0, 0, 0, 0, false),
        };
        let sum = |f: fn(&StatsShard) -> &AtomicU64| -> u64 {
            self.stats.iter().map(|s| f(s).load(Ordering::Relaxed)).sum()
        };
        EngineStats {
            students_loaded: self.students_loaded,
            sections_loaded: self.sections.len(),
            total_capacity,
            total_taken,
            total_granted: sum(|s| &s.granted),
            total_sold_out: sum(|s| &s.sold_out),
            total_dropped: sum(|s| &s.dropped),
            invariant_ok,
            wal_flushed_events: wev,
            wal_flushed_batches: wba,
            wal_flushed_bytes: wby,
            wal_write_syscalls: wsc,
            wal_failed: wfail,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn test_db_with_student(cap: i64) -> Connection {
        let c = Connection::open_in_memory().unwrap();
        c.execute_batch(include_str!("schema.sql")).unwrap();
        c.execute("INSERT INTO tags (name) VALUES ('T1')", []).unwrap();
        c.execute("INSERT INTO teachers (name) VALUES ('Prof')", []).unwrap();
        c.execute("INSERT INTO courses (code, title, credits) VALUES ('C1', 'Course 1', 3)", []).unwrap();
        c.execute("INSERT INTO courses (code, title, credits) VALUES ('C2', 'Course 2', 3)", []).unwrap();
        c.execute(
            "INSERT INTO sections (course_id, teacher_id, capacity, location, day, period_lo, period_hi, week_lo, week_hi, week_mask)
             VALUES (1, 1, ?1, 'R1', 0, 1, 2, 1, 16, 65535)",
            [cap],
        ).unwrap();
        c.execute(
            "INSERT INTO sections (course_id, teacher_id, capacity, location, day, period_lo, period_hi, week_lo, week_hi, week_mask)
             VALUES (2, 1, ?1, 'R2', 0, 2, 3, 1, 16, 65535)",
            [cap],
        ).unwrap();
        c.execute("INSERT INTO tag_plan (tag_id, section_id, kind, quota, min_gpa) VALUES (1, 1, 'elective', 1, 0.0)", []).unwrap();
        c.execute("INSERT INTO tag_plan (tag_id, section_id, kind, quota, min_gpa) VALUES (1, 2, 'elective', 1, 0.0)", []).unwrap();
        for i in 1..=2 {
            c.execute("INSERT INTO users (username, pw_hash, role, display_name) VALUES (?1, 'x', 'student', 'S')", [format!("u{i}")]).unwrap();
            c.execute("INSERT INTO students (user_id, student_no, gpa) VALUES (?1, ?2, 4.0)", rusqlite::params![i, format!("S{i}")]).unwrap();
            c.execute("INSERT INTO student_tags (student_id, tag_id) VALUES (?1, 1)", [i]).unwrap();
        }
        c
    }

    #[test]
    fn engine_enroll_drop_conflict_and_wal_flush() {
        let wal = std::env::temp_dir().join(format!("eng_test_{}.wal", std::process::id()));
        let _ = std::fs::remove_file(&wal);
        let c = test_db_with_student(1);
        let eng = Engine::from_sqlite(&c, &wal).unwrap();

        assert_eq!(eng.try_enroll(1, 1), FastOutcome::Granted);
        assert_eq!(eng.try_enroll(1, 1), FastOutcome::AlreadyEnrolled);
        assert_eq!(eng.try_enroll(1, 2), FastOutcome::QuotaExceeded);
        assert_eq!(eng.try_enroll(2, 1), FastOutcome::SoldOut);

        // Drop returns seat and lets student 2 enroll.
        assert_eq!(eng.drop_enrollment(1, 1), FastOutcome::Dropped);
        assert_eq!(eng.drop_enrollment(1, 1), FastOutcome::NotEnrolled);
        assert_eq!(eng.try_enroll(2, 1), FastOutcome::Granted);

        // Wait for adaptive idle flush.
        std::thread::sleep(Duration::from_millis(60));
        let st = eng.stats();
        assert!(st.invariant_ok);
        assert_eq!(st.total_taken, 1);
        assert_eq!(st.total_granted, 2);
        assert_eq!(st.total_dropped, 1);
        assert_eq!(st.wal_flushed_events, 3);
        assert!(st.wal_write_syscalls <= 2);

        let _ = std::fs::remove_file(&wal);
    }
}
