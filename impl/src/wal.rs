//! Group-commit Write-Ahead Log (WAL) and stateful idempotent crash recovery.
//!
//! Directly implements the write path from `design/DESIGN.md` §3 and
//! `design/OPERATIONS.md` §3, and mirrors the stateful replay model proved in
//! `formal/lean-recovery/Recovery.lean` §9:
//!
//!   handler ──try_enqueue──▶ bounded channel ──drain batch──▶ writer thread
//!            (non-blocking)                                   (write + sync_data)
//!
//! Each record is a fixed 32-byte little-endian frame with a CRC32 checksum so
//! a torn tail write from a crash is cleanly detected and ignored during
//! recovery. Replay tracks granted `request_id`s so retries cannot double-charge
//! a seat (`replayD_retry_noop`), and never grants past section capacity
//! (`replay_prefix_safe`).

use std::collections::{HashMap, HashSet};
use std::fs::{File, OpenOptions};
use std::io::{self, Read, Write};
use std::path::Path;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::mpsc::{self, RecvTimeoutError, SyncSender, TrySendError};
use std::sync::Arc;
use std::thread::{self, JoinHandle};
use std::time::{Duration, Instant};

pub const RECORD_SIZE: usize = 32;
const MAGIC: u8 = 0xC5;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum EventKind {
    Grant = 1,
    Drop = 2,
}

impl EventKind {
    fn from_byte(b: u8) -> Option<Self> {
        match b {
            1 => Some(EventKind::Grant),
            2 => Some(EventKind::Drop),
            _ => None,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Event {
    pub req_id: u64,
    pub student_id: u64,
    pub section_id: u64,
    pub kind: EventKind,
}

impl Event {
    /// Encode as a fixed 32-byte frame:
    /// `[magic:1][kind:1][reserved:2][crc32:4][req_id:8][student_id:8][section_id:8]`
    pub fn encode(&self) -> [u8; RECORD_SIZE] {
        let mut buf = [0u8; RECORD_SIZE];
        buf[0] = MAGIC;
        buf[1] = self.kind as u8;
        buf[8..16].copy_from_slice(&self.req_id.to_le_bytes());
        buf[16..24].copy_from_slice(&self.student_id.to_le_bytes());
        buf[24..32].copy_from_slice(&self.section_id.to_le_bytes());
        let crc = crc32(&buf[8..32]);
        let full_crc = crc ^ ((self.kind as u32) << 24) ^ (MAGIC as u32);
        buf[4..8].copy_from_slice(&full_crc.to_le_bytes());
        buf
    }

    /// Decode a 32-byte frame, verifying magic, kind, and checksum.
    pub fn decode(buf: &[u8; RECORD_SIZE]) -> Option<Self> {
        if buf[0] != MAGIC {
            return None;
        }
        let kind = EventKind::from_byte(buf[1])?;
        if buf[2] != 0 || buf[3] != 0 {
            return None;
        }
        let stored_crc = u32::from_le_bytes(buf[4..8].try_into().ok()?);
        let computed = crc32(&buf[8..32]) ^ ((kind as u32) << 24) ^ (MAGIC as u32);
        if stored_crc != computed {
            return None;
        }
        Some(Event {
            req_id: u64::from_le_bytes(buf[8..16].try_into().ok()?),
            student_id: u64::from_le_bytes(buf[16..24].try_into().ok()?),
            section_id: u64::from_le_bytes(buf[24..32].try_into().ok()?),
            kind,
        })
    }
}

/// Standard IEEE CRC32 (no external crate needed).
fn crc32(data: &[u8]) -> u32 {
    let mut crc: u32 = 0xFFFF_FFFF;
    for &b in data {
        crc ^= b as u32;
        for _ in 0..8 {
            if crc & 1 != 0 {
                crc = (crc >> 1) ^ 0xEDB8_8320;
            } else {
                crc >>= 1;
            }
        }
    }
    !crc
}

#[derive(Clone, Debug)]
pub struct WalConfig {
    /// Maximum number of un-flushed events buffered before backpressure kicks in.
    pub ring_capacity: usize,
    /// Maximum events coalesced into a single `write` + `sync_data` batch.
    pub max_batch: usize,
    /// Maximum time to wait for more events before flushing a partial batch.
    pub flush_interval: Duration,
}

impl Default for WalConfig {
    fn default() -> Self {
        Self {
            ring_capacity: 65_536,
            max_batch: 4_096,
            flush_interval: Duration::from_millis(2),
        }
    }
}

pub struct WalStats {
    pub flushed_events: AtomicU64,
    pub flushed_batches: AtomicU64,
    /// Set to true if the writer hits an I/O error (e.g. disk full).
    /// Callers MUST fail closed once this is set.
    pub failed: AtomicBool,
}

pub struct WalWriter {
    tx: Option<SyncSender<Event>>,
    stats: Arc<WalStats>,
    handle: Option<JoinHandle<io::Result<()>>>,
}

#[derive(Debug, PartialEq, Eq)]
pub enum EnqueueError {
    /// Bounded queue is full — reject the request instead of blocking.
    Full,
    /// Writer has shut down or failed (fail closed).
    Closed,
}

impl WalWriter {
    pub fn open(path: impl AsRef<Path>, cfg: WalConfig) -> io::Result<Self> {
        let mut file = OpenOptions::new()
            .create(true)
            .append(true)
            .read(true)
            .open(path)?;

        let (tx, rx) = mpsc::sync_channel::<Event>(cfg.ring_capacity);
        let stats = Arc::new(WalStats {
            flushed_events: AtomicU64::new(0),
            flushed_batches: AtomicU64::new(0),
            failed: AtomicBool::new(false),
        });
        let writer_stats = stats.clone();

        let handle = thread::Builder::new()
            .name("wal-writer".into())
            .spawn(move || {
                let mut batch: Vec<u8> = Vec::with_capacity(cfg.max_batch * RECORD_SIZE);
                let mut count: u64 = 0;

                loop {
                    let first = match rx.recv_timeout(cfg.flush_interval) {
                        Ok(ev) => Some(ev),
                        Err(RecvTimeoutError::Timeout) => None,
                        Err(RecvTimeoutError::Disconnected) => break,
                    };

                    if let Some(ev) = first {
                        batch.extend_from_slice(&ev.encode());
                        count += 1;
                        let deadline = Instant::now() + cfg.flush_interval;
                        while (count as usize) < cfg.max_batch {
                            match rx.try_recv() {
                                Ok(ev) => {
                                    batch.extend_from_slice(&ev.encode());
                                    count += 1;
                                }
                                Err(_) => {
                                    if Instant::now() >= deadline {
                                        break;
                                    }
                                    thread::yield_now();
                                    if let Ok(ev) = rx.try_recv() {
                                        batch.extend_from_slice(&ev.encode());
                                        count += 1;
                                    } else {
                                        break;
                                    }
                                }
                            }
                        }
                    }

                    if !batch.is_empty() {
                        if let Err(e) = file.write_all(&batch).and_then(|_| file.sync_data()) {
                            writer_stats.failed.store(true, Ordering::Release);
                            return Err(e);
                        }
                        writer_stats.flushed_events.fetch_add(count, Ordering::Relaxed);
                        writer_stats.flushed_batches.fetch_add(1, Ordering::Relaxed);
                        batch.clear();
                        count = 0;
                    }
                }

                // Drain anything left after sender dropped.
                while let Ok(ev) = rx.try_recv() {
                    batch.extend_from_slice(&ev.encode());
                    count += 1;
                }
                if !batch.is_empty() {
                    if let Err(e) = file.write_all(&batch).and_then(|_| file.sync_data()) {
                        writer_stats.failed.store(true, Ordering::Release);
                        return Err(e);
                    }
                    writer_stats.flushed_events.fetch_add(count, Ordering::Relaxed);
                    writer_stats.flushed_batches.fetch_add(1, Ordering::Relaxed);
                }
                Ok(())
            })?;

        Ok(Self {
            tx: Some(tx),
            stats,
            handle: Some(handle),
        })
    }

    /// Non-blocking enqueue. Never performs disk I/O or waits for the writer.
    #[inline]
    pub fn try_enqueue(&self, ev: Event) -> Result<(), EnqueueError> {
        if self.stats.failed.load(Ordering::Acquire) {
            return Err(EnqueueError::Closed);
        }
        let Some(tx) = self.tx.as_ref() else {
            return Err(EnqueueError::Closed);
        };
        match tx.try_send(ev) {
            Ok(()) => Ok(()),
            Err(TrySendError::Full(_)) => Err(EnqueueError::Full),
            Err(TrySendError::Disconnected(_)) => Err(EnqueueError::Closed),
        }
    }

    pub fn stats(&self) -> (u64, u64, bool) {
        (
            self.stats.flushed_events.load(Ordering::Relaxed),
            self.stats.flushed_batches.load(Ordering::Relaxed),
            self.stats.failed.load(Ordering::Acquire),
        )
    }

    /// Flush all queued events and wait for the writer thread to exit.
    pub fn shutdown(mut self) -> io::Result<(u64, u64)> {
        self.tx.take();
        if let Some(h) = self.handle.take() {
            h.join().expect("wal writer panicked")?;
        }
        Ok((
            self.stats.flushed_events.load(Ordering::Relaxed),
            self.stats.flushed_batches.load(Ordering::Relaxed),
        ))
    }
}

impl Drop for WalWriter {
    fn drop(&mut self) {
        self.tx.take();
        if let Some(h) = self.handle.take() {
            let _ = h.join();
        }
    }
}

/// Recovered state after replaying a WAL file.
#[derive(Debug, Default, PartialEq, Eq)]
pub struct ReplayState {
    /// Seats taken per section.
    pub taken: HashMap<u64, u32>,
    /// Request IDs of already-granted events (idempotency table).
    pub seen_grants: HashSet<u64>,
    /// Number of valid records applied (or idempotently skipped).
    pub valid_records: usize,
    /// True if recovery stopped early due to a truncated or corrupt tail record.
    pub truncated_tail: bool,
}

impl ReplayState {
    /// Apply a single event using the stateful idempotent transition from
    /// `formal/lean-recovery/Recovery.lean` §9.
    pub fn apply(&mut self, ev: Event, capacities: &HashMap<u64, u32>) {
        self.valid_records += 1;
        match ev.kind {
            EventKind::Grant => {
                if self.seen_grants.contains(&ev.req_id) {
                    // Retry: idempotent no-op.
                    return;
                }
                let cap = capacities.get(&ev.section_id).copied().unwrap_or(0);
                let cur = self.taken.entry(ev.section_id).or_insert(0);
                if *cur < cap {
                    *cur += 1;
                    self.seen_grants.insert(ev.req_id);
                }
            }
            EventKind::Drop => {
                if let Some(cur) = self.taken.get_mut(&ev.section_id) {
                    if *cur > 0 {
                        *cur -= 1;
                    }
                }
            }
        }
    }
}

/// Replay a WAL file from byte 0, stopping cleanly at any truncated or
/// checksum-invalid tail frame.
pub fn replay_bytes(data: &[u8], capacities: &HashMap<u64, u32>) -> ReplayState {
    let mut state = ReplayState::default();
    let mut offset = 0usize;
    while offset + RECORD_SIZE <= data.len() {
        let frame: &[u8; RECORD_SIZE] = data[offset..offset + RECORD_SIZE].try_into().unwrap();
        match Event::decode(frame) {
            Some(ev) => state.apply(ev, capacities),
            None => {
                state.truncated_tail = true;
                return state;
            }
        }
        offset += RECORD_SIZE;
    }
    if offset < data.len() {
        state.truncated_tail = true;
    }
    state
}

pub fn replay_file(path: impl AsRef<Path>, capacities: &HashMap<u64, u32>) -> io::Result<ReplayState> {
    let mut data = Vec::new();
    File::open(path)?.read_to_end(&mut data)?;
    Ok(replay_bytes(&data, capacities))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn temp_wal(name: &str) -> std::path::PathBuf {
        std::env::temp_dir().join(format!(
            "course_select_wal_{name}_{}.wal",
            std::process::id()
        ))
    }

    #[test]
    fn encode_decode_roundtrip_and_checksum() {
        let ev = Event { req_id: 42, student_id: 7, section_id: 99, kind: EventKind::Grant };
        let mut bytes = ev.encode();
        assert_eq!(Event::decode(&bytes), Some(ev));

        // Flip one bit anywhere -> checksum catches it.
        bytes[15] ^= 0x01;
        assert_eq!(Event::decode(&bytes), None);
    }

    #[test]
    fn group_commit_flushes_and_replays() {
        let path = temp_wal("group_commit");
        let _ = std::fs::remove_file(&path);

        let cfg = WalConfig {
            ring_capacity: 1024,
            max_batch: 64,
            flush_interval: Duration::from_millis(5),
        };
        let writer = WalWriter::open(&path, cfg).unwrap();
        for i in 0..100u64 {
            writer
                .try_enqueue(Event {
                    req_id: i,
                    student_id: i % 10,
                    section_id: 1,
                    kind: EventKind::Grant,
                })
                .unwrap();
        }
        let (events, batches) = writer.shutdown().unwrap();
        assert_eq!(events, 100);
        assert!(batches >= 1 && batches <= 100);

        let caps = HashMap::from([(1u64, 40u32)]);
        let st = replay_file(&path, &caps).unwrap();
        assert!(!st.truncated_tail);
        assert_eq!(st.valid_records, 100);
        assert_eq!(st.taken[&1], 40, "replay must never oversell capacity");
        assert_eq!(st.seen_grants.len(), 40);

        let _ = std::fs::remove_file(&path);
    }

    #[test]
    fn retry_is_idempotent_in_replay() {
        let caps = HashMap::from([(10u64, 5u32)]);
        let ev = Event { req_id: 777, student_id: 1, section_id: 10, kind: EventKind::Grant };
        let mut raw = Vec::new();
        raw.extend_from_slice(&ev.encode());
        raw.extend_from_slice(&ev.encode()); // duplicate retry
        raw.extend_from_slice(&ev.encode()); // triplicate retry

        let st = replay_bytes(&raw, &caps);
        assert_eq!(st.taken[&10], 1, "duplicate req_id must consume only one seat");
        assert_eq!(st.seen_grants.len(), 1);
    }

    #[test]
    fn crash_at_every_byte_prefix_never_oversells() {
        let caps = HashMap::from([(1u64, 3u32), (2u64, 2u32)]);
        let events = [
            Event { req_id: 1, student_id: 1, section_id: 1, kind: EventKind::Grant },
            Event { req_id: 2, student_id: 2, section_id: 1, kind: EventKind::Grant },
            Event { req_id: 3, student_id: 3, section_id: 2, kind: EventKind::Grant },
            Event { req_id: 4, student_id: 4, section_id: 1, kind: EventKind::Grant },
            Event { req_id: 5, student_id: 5, section_id: 1, kind: EventKind::Grant }, // over cap
            Event { req_id: 6, student_id: 1, section_id: 1, kind: EventKind::Drop },
            Event { req_id: 7, student_id: 6, section_id: 1, kind: EventKind::Grant },
        ];
        let mut raw = Vec::new();
        for ev in events {
            raw.extend_from_slice(&ev.encode());
        }

        for len in 0..=raw.len() {
            let st = replay_bytes(&raw[..len], &caps);
            for (&sec, &cap) in &caps {
                let taken = st.taken.get(&sec).copied().unwrap_or(0);
                assert!(taken <= cap, "oversell at prefix len={len} sec={sec}: {taken} > {cap}");
            }
            if len % RECORD_SIZE != 0 {
                assert!(st.truncated_tail, "expected truncated_tail at len={len}");
            } else {
                assert!(!st.truncated_tail, "unexpected truncated_tail at len={len}");
            }
        }
    }

    #[test]
    fn bounded_ring_applies_backpressure() {
        let path = temp_wal("backpressure");
        let _ = std::fs::remove_file(&path);
        let cfg = WalConfig {
            ring_capacity: 1,
            max_batch: 1,
            flush_interval: Duration::from_millis(200),
        };
        let writer = WalWriter::open(&path, cfg).unwrap();
        let mut saw_full = false;
        for i in 0..500u64 {
            if writer.try_enqueue(Event {
                req_id: i,
                student_id: 1,
                section_id: 1,
                kind: EventKind::Grant,
            }) == Err(EnqueueError::Full)
            {
                saw_full = true;
                break;
            }
        }
        let _ = writer.shutdown();
        let _ = std::fs::remove_file(&path);
        assert!(saw_full, "bounded queue should return Full under burst instead of blocking");
    }
}
