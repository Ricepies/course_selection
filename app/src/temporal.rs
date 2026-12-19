//! Temporal conflict logic.
//!
//! This mirrors `formal/lean-temporal/Temporal.lean`. The mask trick is the
//! point: a course's week pattern compiles to a `u64` once, at insert time, and
//! the conflict check on the hot path is a single AND. See the Lean proof
//! `weekMask_testBit` for why the mask agrees with the semantic predicate, and
//! `conflictFree_cons` for why an incremental check is equivalent to the full
//! pairwise check.

/// Weeks 1..64 as bits 0..63.
pub const MAX_WEEKS: u32 = 64;

/// Build a week mask from a range and parity flags.
///
/// `odd`/`even` both false would mean "no weeks", which is rejected upstream
/// rather than silently producing an empty mask (an empty mask makes every
/// section non-conflicting, which would be a silent correctness hole).
pub fn week_mask(lo: u32, hi: u32, odd: bool, even: bool) -> u64 {
    let mut m = 0u64;
    let lo = lo.max(1);
    let hi = hi.min(MAX_WEEKS);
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

/// A meeting slot. Mirrors `Session` in the Lean development.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Slot {
    pub day: u8,
    pub period_lo: u8,
    pub period_hi: u8,
    pub week_mask: u64,
}

impl Slot {
    /// Do two slots meet at the same day, overlapping periods, in a common week?
    ///
    /// The week test is one AND. The period test is two comparisons. Both are
    /// branch-predictable and allocation-free, which is what makes this usable
    /// on the hot path.
    #[inline]
    pub fn overlaps(&self, other: &Slot) -> bool {
        self.day == other.day
            && self.period_lo <= other.period_hi
            && other.period_lo <= self.period_hi
            && (self.week_mask & other.week_mask) != 0
    }
}

/// Is the candidate slot free of conflicts against an existing timetable?
///
/// This is the incremental check: one linear pass. `conflictFree_cons` in the
/// Lean development proves this is equivalent to re-checking every pair.
pub fn conflicts_with_any(candidate: &Slot, existing: &[Slot]) -> Option<usize> {
    existing.iter().position(|s| candidate.overlaps(s))
}

/// Human-readable week description, for display only.
pub fn describe_weeks(lo: u32, hi: u32, odd: bool, even: bool) -> String {
    let parity = match (odd, even) {
        (true, true) => "",
        (true, false) => " odd",
        (false, true) => " even",
        (false, false) => " (never)",
    };
    if lo == hi {
        format!("week {}{}", lo, parity)
    } else {
        format!("weeks {}-{}{}", lo, hi, parity)
    }
}

pub const DAY_NAMES: [&str; 7] = ["Mon", "Tue", "Wed", "Thu", "Fri", "Sat", "Sun"];

pub fn describe_day(d: u8) -> &'static str {
    DAY_NAMES.get(d as usize).copied().unwrap_or("?")
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn odd_and_even_never_collide() {
        let odd = week_mask(1, 16, true, false);
        let even = week_mask(1, 16, false, true);
        assert_eq!(odd & even, 0);
        assert_eq!(odd | even, week_mask(1, 16, true, true));
    }

    #[test]
    fn mask_matches_predicate() {
        // The property the Lean proof establishes, spot-checked in Rust.
        for lo in 1..=8u32 {
            for hi in lo..=12u32 {
                for &(o, e) in &[(true, false), (false, true), (true, true)] {
                    let m = week_mask(lo, hi, o, e);
                    for w in 1..=64u32 {
                        let expected = w >= lo
                            && w <= hi
                            && ((o && w % 2 == 1) || (e && w % 2 == 0));
                        let actual = (m >> (w - 1)) & 1 == 1;
                        assert_eq!(actual, expected, "lo={lo} hi={hi} o={o} e={e} w={w}");
                    }
                }
            }
        }
    }

    #[test]
    fn overlap_is_symmetric() {
        let a = Slot { day: 1, period_lo: 1, period_hi: 2, week_mask: week_mask(1, 16, true, true) };
        let b = Slot { day: 1, period_lo: 2, period_hi: 3, week_mask: week_mask(2, 8, true, true) };
        assert_eq!(a.overlaps(&b), b.overlaps(&a));
        assert!(a.overlaps(&b));
    }

    #[test]
    fn different_days_never_overlap() {
        let a = Slot { day: 1, period_lo: 1, period_hi: 8, week_mask: week_mask(1, 64, true, true) };
        let b = Slot { day: 2, period_lo: 1, period_hi: 8, week_mask: week_mask(1, 64, true, true) };
        assert!(!a.overlaps(&b));
    }

    #[test]
    fn disjoint_weeks_never_overlap() {
        let a = Slot { day: 1, period_lo: 1, period_hi: 2, week_mask: week_mask(1, 8, true, false) };
        let b = Slot { day: 1, period_lo: 1, period_hi: 2, week_mask: week_mask(1, 8, false, true) };
        assert!(!a.overlaps(&b));
    }

    #[test]
    fn boundary_periods() {
        // Touching endpoints DO overlap (period 2 ends where period 2 begins).
        let a = Slot { day: 0, period_lo: 1, period_hi: 2, week_mask: 1 };
        let b = Slot { day: 0, period_lo: 2, period_hi: 3, week_mask: 1 };
        assert!(a.overlaps(&b));
        // Adjacent but non-touching do not.
        let c = Slot { day: 0, period_lo: 3, period_hi: 4, week_mask: 1 };
        assert!(!a.overlaps(&c));
    }
}
