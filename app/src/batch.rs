//! Batch course-data entry for a cohort.
//!
//! The administrator pastes one line per section in a simple pipe-delimited
//! format. Each line creates (or reuses) a course, a teacher, and a section,
//! then attaches it to the cohort's plan -- all in one transaction, so a typo
//! on line 7 does not leave lines 1-6 half-inserted.
//!
//! Format (fields separated by `|`, whitespace trimmed):
//!
//!   code | title | credits | teacher | capacity | location | day | periods | weeks | kind | quota | min_gpa
//!
//!   code      e.g. CS201 (reused if the course already exists)
//!   title     e.g. Algorithms
//!   credits   integer
//!   teacher   e.g. Dr. Ada (reused if the teacher already exists)
//!   capacity  integer >= 1
//!   location  free text
//!   day       Mon Tue Wed Thu Fri Sat Sun (or 0-6)
//!   periods   "1-2" or a single "3"
//!   weeks     "1-16", "1-16 odd", "1-16 even", or a single "5"
//!   kind      required | elective
//!   quota     integer (electives: max number a student may take; 0 for required)
//!   min_gpa   decimal (electives only; 0 = no restriction)
//!
//! Lines starting with `#` and blank lines are ignored, so the admin can paste
//! a commented template.

use crate::temporal::week_mask;

#[derive(Debug, Clone, PartialEq)]
pub struct BatchRow {
    pub code: String,
    pub title: String,
    pub credits: i64,
    pub teacher: String,
    pub capacity: i64,
    pub location: String,
    pub day: u8,
    pub period_lo: u8,
    pub period_hi: u8,
    pub week_lo: u32,
    pub week_hi: u32,
    pub weeks_odd: bool,
    pub weeks_even: bool,
    pub kind: String,
    pub quota: i64,
    pub min_gpa: f64,
}

impl BatchRow {
    pub fn week_mask(&self) -> u64 {
        week_mask(self.week_lo, self.week_hi, self.weeks_odd, self.weeks_even)
    }
}

/// Parse a whole textarea. Returns the parsed rows and, separately, a list of
/// human-readable errors keyed by line number. If `errors` is non-empty the
/// caller should reject the whole batch (all-or-nothing).
pub fn parse_batch(input: &str) -> (Vec<BatchRow>, Vec<String>) {
    let mut rows = Vec::new();
    let mut errors = Vec::new();
    for (lineno, raw) in input.lines().enumerate() {
        let line = raw.trim();
        if line.is_empty() || line.starts_with('#') {
            continue;
        }
        match parse_line(line) {
            Ok(row) => rows.push(row),
            Err(e) => errors.push(format!("line {}: {}", lineno + 1, e)),
        }
    }
    (rows, errors)
}

fn parse_line(line: &str) -> Result<BatchRow, String> {
    let f: Vec<&str> = line.split('|').map(|s| s.trim()).collect();
    if f.len() != 12 {
        return Err(format!(
            "expected 12 fields separated by |, found {}",
            f.len()
        ));
    }
    let code = f[0].to_string();
    if code.is_empty() {
        return Err("course code is empty".into());
    }
    let title = f[1].to_string();
    if title.is_empty() {
        return Err("title is empty".into());
    }
    let credits: i64 = f[2].parse().map_err(|_| format!("credits '{}' is not a number", f[2]))?;
    if credits < 0 {
        return Err("credits must be >= 0".into());
    }
    let teacher = f[3].to_string();
    if teacher.is_empty() {
        return Err("teacher is empty".into());
    }
    let capacity: i64 = f[4].parse().map_err(|_| format!("capacity '{}' is not a number", f[4]))?;
    if capacity < 1 {
        return Err("capacity must be >= 1".into());
    }
    let location = f[5].to_string();

    let day = parse_day(f[6]).ok_or_else(|| {
        format!("day '{}' is not one of Mon Tue Wed Thu Fri Sat Sun (or 0-6)", f[6])
    })?;

    let (period_lo, period_hi) = parse_range(f[7], "periods")
        .ok_or_else(|| format!("periods '{}' should be like '1-2' or '3'", f[7]))?;
    if period_lo < 1 || period_hi < period_lo {
        return Err("periods must be >= 1 and ordered lo-hi".into());
    }

    let (week_lo, week_hi, odd, even) = parse_weeks(f[8])
        .ok_or_else(|| format!("weeks '{}' should be like '1-16', '1-16 odd', '1-16 even' or '5'", f[8]))?;
    if week_lo < 1 || week_hi > 64 || week_hi < week_lo {
        return Err("weeks must be within 1-64 and ordered lo-hi".into());
    }

    let kind = match f[9].to_ascii_lowercase().as_str() {
        "required" | "compulsory" => "required".to_string(),
        "elective" | "optional" => "elective".to_string(),
        other => return Err(format!("kind '{}' must be required or elective", other)),
    };

    let quota: i64 = f[10].parse().map_err(|_| format!("quota '{}' is not a number", f[10]))?;
    if quota < 0 {
        return Err("quota must be >= 0".into());
    }
    let min_gpa: f64 = f[11].parse().map_err(|_| format!("min_gpa '{}' is not a number", f[11]))?;
    if !(0.0..=5.0).contains(&min_gpa) {
        return Err("min_gpa must be between 0 and 5".into());
    }

    let is_required = kind == "required";
    Ok(BatchRow {
        code,
        title,
        credits,
        teacher,
        capacity,
        location,
        day,
        period_lo,
        period_hi,
        week_lo,
        week_hi,
        weeks_odd: odd,
        weeks_even: even,
        kind,
        quota: if is_required { 0 } else { quota },
        min_gpa: if is_required { 0.0 } else { min_gpa },
    })
}

fn parse_day(s: &str) -> Option<u8> {
    if let Ok(n) = s.parse::<u8>() {
        if n <= 6 {
            return Some(n);
        }
    }
    match s.to_ascii_lowercase().as_str() {
        "mon" | "monday" => Some(0),
        "tue" | "tues" | "tuesday" => Some(1),
        "wed" | "wednesday" => Some(2),
        "thu" | "thur" | "thurs" | "thursday" => Some(3),
        "fri" | "friday" => Some(4),
        "sat" | "saturday" => Some(5),
        "sun" | "sunday" => Some(6),
        _ => None,
    }
}

fn parse_range(s: &str, _what: &str) -> Option<(u8, u8)> {
    if let Some((a, b)) = s.split_once('-') {
        let lo: u8 = a.trim().parse().ok()?;
        let hi: u8 = b.trim().parse().ok()?;
        Some((lo, hi))
    } else {
        let v: u8 = s.trim().parse().ok()?;
        Some((v, v))
    }
}

fn parse_weeks(s: &str) -> Option<(u32, u32, bool, bool)> {
    let parts: Vec<&str> = s.split_whitespace().collect();
    if parts.is_empty() || parts.len() > 2 {
        return None;
    }
    let (lo, hi) = parse_range(parts[0], "weeks").map(|(a, b)| (a as u32, b as u32))?;
    let (odd, even) = match parts.get(1).map(|p| p.to_ascii_lowercase()).as_deref() {
        None => (true, true),
        Some("odd") => (true, false),
        Some("even") => (false, true),
        Some("both") => (true, true),
        Some(_) => return None,
    };
    Some((lo, hi, odd, even))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parses_a_full_row() {
        let (rows, errs) = parse_batch(
            "CS201 | Algorithms | 4 | Dr. Ada | 60 | Hall A | Mon | 1-2 | 1-16 odd | required | 0 | 0",
        );
        assert!(errs.is_empty(), "{errs:?}");
        assert_eq!(rows.len(), 1);
        let r = &rows[0];
        assert_eq!(r.code, "CS201");
        assert_eq!(r.credits, 4);
        assert_eq!(r.day, 0);
        assert_eq!((r.period_lo, r.period_hi), (1, 2));
        assert_eq!((r.week_lo, r.week_hi), (1, 16));
        assert!(r.weeks_odd && !r.weeks_even);
        assert_eq!(r.kind, "required");
        // The mask agrees with the semantic week predicate.
        assert_ne!(r.week_mask() & 1, 0); // week 1 set
        assert_eq!(r.week_mask() & 2, 0); // week 2 not set
    }

    #[test]
    fn ignores_comments_and_blank_lines() {
        let input = "# header\n\n  \nCS201 | A | 3 | T | 10 | R | Tue | 3 | 5 | elective | 1 | 3.0\n# trailing\n";
        let (rows, errs) = parse_batch(input);
        assert!(errs.is_empty(), "{errs:?}");
        assert_eq!(rows.len(), 1);
        assert_eq!(rows[0].day, 1);
        assert_eq!(rows[0].quota, 1);
        assert_eq!(rows[0].min_gpa, 3.0);
        assert_eq!(rows[0].week_lo, 5);
        assert_eq!(rows[0].week_hi, 5);
        assert!(rows[0].weeks_odd && rows[0].weeks_even);
    }

    #[test]
    fn reports_line_numbers() {
        let input = "CS201 | A | 3 | T | 10 | R | Mon | 1 | 1-16 | required | 0 | 0\nbad line\n";
        let (rows, errs) = parse_batch(input);
        assert_eq!(rows.len(), 1);
        assert_eq!(errs.len(), 1);
        assert!(errs[0].starts_with("line 2:"), "{errs:?}");
    }

    #[test]
    fn rejects_bad_values() {
        for bad in [
            "CS201 | A | x | T | 10 | R | Mon | 1 | 1-16 | required | 0 | 0",   // credits
            "CS201 | A | 3 | T | 0 | R | Mon | 1 | 1-16 | required | 0 | 0",   // capacity
            "CS201 | A | 3 | T | 10 | R | Funday | 1 | 1-16 | required | 0 | 0", // day
            "CS201 | A | 3 | T | 10 | R | Mon | 5-2 | 1-16 | required | 0 | 0", // period order
            "CS201 | A | 3 | T | 10 | R | Mon | 1 | 1-99 | required | 0 | 0",  // week range
            "CS201 | A | 3 | T | 10 | R | Mon | 1 | 1-16 | maybe | 0 | 0",     // kind
            "CS201 | A | 3 | T | 10 | R | Mon | 1 | 1-16 | elective | 1 | 9.9", // gpa range
        ] {
            let (_r, e) = parse_batch(bad);
            assert!(!e.is_empty(), "should have rejected: {bad}");
        }
    }
}
