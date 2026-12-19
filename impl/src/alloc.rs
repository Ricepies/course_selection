//! Lock-free striped seat allocator.
//!
//! The hot path: a request arrives, we CAS a seat out of one stripe of one
//! section. No mutex, no allocation, no syscall. Total remaining seats is the
//! sum over stripes.
//!
//! Design notes that the code alone does not convey:
//!
//! * Each stripe is padded to a full cache line. Two stripes in one line would
//!   false-share, and under a herd that turns the whole thing into a MESI storm
//!   where adding cores *reduces* throughput.
//! * We align to 128 bytes, not 64. x86-64 lines are 64B, but Apple Silicon
//!   and some ARM server parts fetch 128B pairs, so 128 is the safe choice when
//!   the binary may run on either.
//! * On a failed CAS we rescan the *other* stripes before declaring sold out.
//!   Without that, striping converts a genuinely available seat into a spurious
//!   rejection whenever the chosen stripe happens to be drained.

use std::sync::atomic::{AtomicU32, Ordering};

/// Cache line for x86-64 is 64B; ARM server parts and Apple Silicon prefer 128.
/// Aligning to the larger value is correct everywhere and costs only padding.
#[allow(dead_code)]
const CACHE_LINE: usize = 128;

#[repr(align(128))]
struct Stripe {
    count: AtomicU32,
}

pub struct Section {
    /// One padded counter per stripe. `Box<[Stripe]>` keeps the stripes
    /// contiguous so a scan touches sequential lines rather than chasing
    /// pointers, which matters for the victim-rescan path.
    stripes: Box<[Stripe]>,
    /// Total seats, retained so the invariant `sum(stripes) <= cap` is
    /// checkable and so we can size the mask.
    #[allow(dead_code)]
    cap: u32,
    /// Mask of non-empty stripes, one bit per stripe. Lets the victim scan skip
    /// drained stripes with a single load + `trailing_zeros` instead of a full
    /// linear walk. Only meaningful as a *hint*: it may be stale, and we never
    /// trust it for correctness, only for choosing where to try.
    nonempty: std::sync::atomic::AtomicU64,
}

impl Section {
    pub fn new(cap: u32, stripes: usize) -> Self {
        assert!(stripes > 0 && stripes <= 64, "stripe count must fit the hint mask");
        let mut v = Vec::with_capacity(stripes);
        // Spread capacity evenly; the remainder goes to the first stripes so the
        // sum is exactly `cap`.
        let base = cap / stripes as u32;
        let rem = cap % stripes as u32;
        for i in 0..stripes {
            v.push(Stripe {
                count: AtomicU32::new(base + if (i as u32) < rem { 1 } else { 0 }),
            });
        }
        let mut mask = 0u64;
        for (i, s) in v.iter().enumerate() {
            if s.count.load(Ordering::Relaxed) > 0 {
                mask |= 1 << i;
            }
        }
        Section {
            stripes: v.into_boxed_slice(),
            cap,
            nonempty: std::sync::atomic::AtomicU64::new(mask),
        }
    }

    #[inline(always)]
    fn n_stripes(&self) -> usize {
        self.stripes.len()
    }

    /// Attempt to take one seat, preferring `preferred` stripe.
    ///
    /// Returns true iff a seat was taken. The CAS on the stripe counter is the
    /// linearization point: of two racing callers, exactly one observes the
    /// transition that consumed the last seat.
    ///
    /// Ordering: `AcqRel` on success is required. The acquire half orders the
    /// caller's subsequent writes to its own schedule against this seat claim,
    /// so an observer that sees the decrement also sees the schedule update.
    #[inline]
    pub fn try_acquire(&self, preferred: usize) -> bool {
        let n = self.n_stripes();
        let start = preferred % n;

        // Fast path: the stripe we expect to have capacity.
        if self.try_stripe(start) {
            return true;
        }

        // Victim rescan. Use the nonempty hint to skip drained stripes in O(1)
        // each, then fall back to a linear walk if the hint looks empty but the
        // section is not actually sold out (the hint is only a hint).
        let hint = self.nonempty.load(Ordering::Relaxed);
        let mut word = hint;
        while word != 0 {
            let i = word.trailing_zeros() as usize;
            word &= word - 1; // clear lowest set bit
            if i != start && self.try_stripe(i) {
                return true;
            }
        }

        // Hint was stale or every hinted stripe drained under us. Walk the rest.
        for i in 0..n {
            if i != start && self.try_stripe(i) {
                return true;
            }
        }
        false
    }

    #[inline(always)]
    fn try_stripe(&self, i: usize) -> bool {
        let s = &self.stripes[i];
        let mut cur = s.count.load(Ordering::Relaxed);
        loop {
            if cur == 0 {
                // Mark drained so future scans skip it. Relaxed is fine: this is
                // a hint, and a stale "non-empty" only costs a wasted CAS.
                self.nonempty
                    .fetch_and(!(1u64 << i), Ordering::Relaxed);
                return false;
            }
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

    /// Seats remaining. Sums stripes; used for reporting and invariant checks,
    /// NOT on the hot path.
    #[inline]
    pub fn remaining(&self) -> u32 {
        self.stripes
            .iter()
            .map(|s| s.count.load(Ordering::Relaxed))
            .sum()
    }

    #[allow(dead_code)]
    #[inline]
    pub fn capacity(&self) -> u32 {
        self.cap
    }
}

/// A timetable occupying a week mask plus day/period slots.
///
/// The mask trick: weeks 1..64 become bits. Odd weeks, even weeks, a range, or a
/// single week all collapse to one `u64` computed once at publish time. The
/// conflict check on the hot path is then a single AND.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Slot {
    pub day: u8,
    pub period_lo: u8,
    pub period_hi: u8,
    pub week_mask: u64,
}

impl Slot {
    /// True iff the two slots meet at the same day, overlapping periods, in a
    /// common week. One AND decides the week question.
    #[inline(always)]
    pub fn overlaps(&self, other: &Slot) -> bool {
        self.day == other.day
            && self.period_lo <= other.period_hi
            && other.period_lo <= self.period_hi
            && (self.week_mask & other.week_mask) != 0
    }
}

/// Build a week mask from a range and a parity selector, the way a registrar
/// would describe a course.
#[inline]
pub fn week_mask(lo: u32, hi: u32, odd: bool, even: bool) -> u64 {
    let mut m = 0u64;
    let lo = lo.max(1);
    let hi = hi.min(64);
    let mut w = lo;
    while w <= hi {
        let take = (odd && w % 2 == 1) || (even && w % 2 == 0);
        if take {
            m |= 1u64 << (w - 1);
        }
        w += 1;
    }
    m
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::Arc;
    use std::thread;

    #[test]
    fn no_oversell_single_thread() {
        let s = Section::new(10, 4);
        for _ in 0..10 {
            assert!(s.try_acquire(0));
        }
        assert!(!s.try_acquire(0));
        assert_eq!(s.remaining(), 0);
    }

    #[test]
    fn no_oversell_concurrent() {
        // The whole point: N threads race for C seats, exactly C succeed.
        for &(threads, cap) in &[(8usize, 100u32), (32, 1000), (36, 1)] {
            let s = Arc::new(Section::new(cap, 8));
            let mut hs = Vec::new();
            let won = Arc::new(AtomicU32::new(0));
            for t in 0..threads {
                let s = Arc::clone(&s);
                let won = Arc::clone(&won);
                hs.push(thread::spawn(move || {
                    let mut got = 0u32;
                    for i in 0..(cap as usize * 2) {
                        if s.try_acquire(t + i) {
                            got += 1;
                        }
                    }
                    won.fetch_add(got, Ordering::Relaxed);
                }));
            }
            for h in hs {
                h.join().unwrap();
            }
            assert_eq!(
                won.load(Ordering::Relaxed),
                cap,
                "granted seats must equal capacity exactly, threads={} cap={}",
                threads,
                cap
            );
            assert_eq!(s.remaining(), 0);
        }
    }

    #[test]
    fn striping_does_not_hide_seats() {
        // A section whose stripes are unevenly drained must still yield every
        // seat. This is the "victim rescan" property in miniature.
        let s = Section::new(8, 8);
        // Drain stripe 0 hard by always preferring it.
        for _ in 0..4 {
            assert!(s.try_acquire(0));
        }
        // Now hammer a preferred index that maps to the drained stripe.
        let mut got = 0;
        while s.try_acquire(0) {
            got += 1;
        }
        assert_eq!(got, 4, "remaining seats must be reachable via victim rescan");
        assert_eq!(s.remaining(), 0);
    }

    #[test]
    fn week_mask_semantics() {
        // Odd weeks of a 1..10 term.
        let m = week_mask(1, 10, true, false);
        assert_eq!(m.count_ones(), 5);
        assert_ne!(m & (1 << 0), 0); // week 1
        assert_eq!(m & (1 << 1), 0); // week 2 excluded
        assert_ne!(m & (1 << 8), 0); // week 9

        // Both parities over the same range == plain range.
        assert_eq!(week_mask(1, 10, true, true), week_mask(1, 10, true, false) | week_mask(1, 10, false, true));
    }

    #[test]
    fn overlap_symmetry() {
        let a = Slot { day: 1, period_lo: 1, period_hi: 2, week_mask: week_mask(1, 16, true, true) };
        let b = Slot { day: 1, period_lo: 2, period_hi: 3, week_mask: week_mask(2, 8, true, true) };
        let c = Slot { day: 2, period_lo: 1, period_hi: 2, week_mask: week_mask(1, 16, true, true) };
        let d = Slot { day: 1, period_lo: 1, period_hi: 2, week_mask: week_mask(1, 16, true, false) };
        let e = Slot { day: 1, period_lo: 1, period_hi: 2, week_mask: week_mask(1, 16, false, true) };
        assert!(a.overlaps(&b) && b.overlaps(&a));
        assert!(!a.overlaps(&c) && !c.overlaps(&a));
        // Odd and even weeks never collide even at the same slot.
        assert!(!d.overlaps(&e) && !e.overlaps(&d));
    }

    #[test]
    fn incremental_check_matches_pairwise() {
        // conflictFree (x :: xs) = conflictFree xs && xs.all(not overlap x)
        let slots = vec![
            Slot { day: 1, period_lo: 1, period_hi: 2, week_mask: week_mask(1, 16, true, false) },
            Slot { day: 1, period_lo: 3, period_hi: 4, week_mask: week_mask(1, 16, true, false) },
            Slot { day: 2, period_lo: 1, period_hi: 2, week_mask: week_mask(1, 16, false, true) },
        ];
        let pairwise = || {
            for i in 0..slots.len() {
                for j in (i + 1)..slots.len() {
                    if slots[i].overlaps(&slots[j]) {
                        return false;
                    }
                }
            }
            true
        };
        let incremental = |x: Slot, xs: &[Slot]| xs.iter().all(|y| !x.overlaps(y));
        assert!(pairwise());
        // Adding a fourth that conflicts with the first must be caught by the
        // single-pass check alone.
        let bad = Slot { day: 1, period_lo: 2, period_hi: 3, week_mask: week_mask(3, 5, true, false) };
        assert!(!incremental(bad, &slots));
    }

    #[test]
    fn stripe_alignment_and_capacity() {
        assert_eq!(std::mem::align_of::<Stripe>(), CACHE_LINE);
        assert_eq!(std::mem::size_of::<Stripe>(), CACHE_LINE);
        let s = Section::new(42, 4);
        assert_eq!(s.capacity(), 42);
        assert_eq!(s.remaining(), 42);
    }
}
