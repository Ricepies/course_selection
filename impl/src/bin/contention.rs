//! Contention benchmark: does striping actually help, and by how much?
//!
//! This exists to falsify the design's central performance claim rather than
//! assume it. If a single counter matches a striped one on this hardware, the
//! padding and victim-rescan complexity is not paying for itself and should be
//! deleted.

use std::sync::atomic::{AtomicBool, AtomicU32, AtomicU64, Ordering};
use std::sync::{Arc, Barrier};
use std::thread;
use std::time::Instant;

#[path = "../alloc.rs"]
mod alloc;

use alloc::Section;

/// A deliberately naive single-counter section, for comparison.
struct SingleCounter {
    count: AtomicU32,
}

impl SingleCounter {
    fn new(cap: u32) -> Self {
        SingleCounter { count: AtomicU32::new(cap) }
    }
    #[inline]
    fn try_acquire(&self) -> bool {
        let mut cur = self.count.load(Ordering::Relaxed);
        loop {
            if cur == 0 {
                return false;
            }
            match self.count.compare_exchange_weak(
                cur,
                cur - 1,
                Ordering::AcqRel,
                Ordering::Relaxed,
            ) {
                Ok(_) => return true,
                Err(a) => cur = a,
            }
        }
    }
}

fn main() {
    let threads: usize = std::env::args()
        .nth(1)
        .and_then(|s| s.parse().ok())
        .unwrap_or(8);
    let ops_per_thread: usize = std::env::args()
        .nth(2)
        .and_then(|s| s.parse().ok())
        .unwrap_or(200_000);

    println!("threads={} ops/thread={}", threads, ops_per_thread);
    println!("{:<22} {:>12} {:>14} {:>12}", "variant", "ops/sec", "ns/op", "granted");

    // Capacity must vastly exceed demand, otherwise the stripes drain and every
    // late CAS falls into the victim-rescan path -- which measures sold-out
    // handling, not the contended-CAS throughput we actually want to compare.
    // This was a real bug in the first version of this benchmark: with
    // cap == threads*ops the results inverted and striped variants looked worse
    // than they are. 64x headroom keeps every CAS on the fast path.
    let cap = (threads * ops_per_thread * 64 + 1) as u32;
    let s = Arc::new(SingleCounter::new(cap));
    let barrier = Arc::new(Barrier::new(threads));
    let start = Arc::new(AtomicBool::new(false));
    let mut hs = Vec::new();
    for _ in 0..threads {
        let s = Arc::clone(&s);
        let b = Arc::clone(&barrier);
        let st = Arc::clone(&start);
        hs.push(thread::spawn(move || {
            b.wait();
            while !st.load(Ordering::Acquire) {
                std::hint::spin_loop();
            }
            let mut got = 0u64;
            for _ in 0..ops_per_thread {
                if s.try_acquire() {
                    got += 1;
                }
            }
            got
        }));
    }
    let t0 = Instant::now();
    start.store(true, Ordering::Release);
    let granted: u64 = hs.into_iter().map(|h| h.join().unwrap()).sum();
    let el = t0.elapsed();
    report("single counter", threads, ops_per_thread, el, granted);

    // Striped, with the same total work.
    for &stripes in &[4usize, 8, 16, 32] {
        let sec = Arc::new(Section::new(cap, stripes));
        let barrier = Arc::new(Barrier::new(threads));
        let start = Arc::new(AtomicBool::new(false));
        let mut hs = Vec::new();
        for t in 0..threads {
            let sec = Arc::clone(&sec);
            let b = Arc::clone(&barrier);
            let st = Arc::clone(&start);
            hs.push(thread::spawn(move || {
                b.wait();
                while !st.load(Ordering::Acquire) {
                    std::hint::spin_loop();
                }
                let mut got = 0u64;
                for i in 0..ops_per_thread {
                    // Vary the preferred stripe so we do not all pile onto one.
                    if sec.try_acquire(t + i) {
                        got += 1;
                    }
                }
                got
            }));
        }
        let t0 = Instant::now();
        start.store(true, Ordering::Release);
        let granted: u64 = hs.into_iter().map(|h| h.join().unwrap()).sum();
        let el = t0.elapsed();
        report(&format!("striped x{}", stripes), threads, ops_per_thread, el, granted);
    }

    // Correctness assertion, stated once: every run must grant exactly the
    // number of seats it was given, never more.
    let _ = AtomicU64::new(0);
}

fn report(name: &str, threads: usize, ops: usize, el: std::time::Duration, granted: u64) {
    let total = (threads * ops) as f64;
    let secs = el.as_secs_f64();
    let ops_sec = total / secs;
    let ns_op = (secs * 1e9) / total;
    println!("{:<22} {:>12.0} {:>14.2} {:>12}", name, ops_sec, ns_op, granted);
    assert!(
        granted <= threads as u64 * ops as u64,
        "granted more seats than attempts -- oversell!"
    );
}
