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

use rusqlite::{params, Connection, OpenFlags, OptionalExtension, Row};
use serde::Serialize;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};

pub type Db = Arc<Mutex<Connection>>;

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
    conn.execute_batch(include_str!("schema.sql"))?;
    Ok(Arc::new(Mutex::new(conn)))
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

    pub fn message(&self) -> String {
        match self {
            Outcome::Granted => "Enrolled successfully.".into(),
            Outcome::AlreadyEnrolled => "You are already enrolled in this section.".into(),
            Outcome::SoldOut => "No seats remaining in this section.".into(),
            Outcome::TimeConflict { with_code } => {
                format!("This clashes with {} on your timetable.", with_code)
            }
            Outcome::QuotaExceeded { quota } => {
                format!("You have already used all {} elective slots.", quota)
            }
            Outcome::GpaTooLow { required, actual } => format!(
                "This elective requires a GPA of {:.2}; yours is {:.2}.",
                required, actual
            ),
            Outcome::NotInPlan => "That section is not part of your course plan.".into(),
        }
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
    let tx = conn.transaction()?;

    // 1. In the student's plan?
    let plan: Option<(String, f64)> = tx
        .query_row(
            "SELECT tp.kind, tp.min_gpa
               FROM tag_plan tp
              WHERE tp.section_id = ?1
                AND tp.tag_id IN (SELECT tag_id FROM student_tags WHERE student_id = ?2)
              ORDER BY tp.kind DESC, tp.min_gpa ASC LIMIT 1",
            params![section_id, student_id],
            |r| Ok((r.get(0)?, r.get(1)?)),
        )
        .optional()?;
    let Some((kind, min_gpa)) = plan else {
        log_decision(&tx, student_id, section_id, &Outcome::NotInPlan)?;
        // Commit: the audit row must survive. Returning without committing
        // would roll it back along with the (empty) transaction.
        tx.commit()?;
        return Ok(Outcome::NotInPlan);
    };

    // 2. Already enrolled? Covers both a genuine second click and a retried
    //    request with the same request_id.
    let already: Option<i64> = tx
        .query_row(
            "SELECT id FROM enrollments WHERE student_id = ?1 AND section_id = ?2",
            params![student_id, section_id],
            |r| r.get(0),
        )
        .optional()?;
    if already.is_some() {
        log_decision(&tx, student_id, section_id, &Outcome::AlreadyEnrolled)?;
        tx.commit()?;
        return Ok(Outcome::AlreadyEnrolled);
    }

    // 3. GPA gate (electives only).
    if kind == "elective" && min_gpa > 0.0 {
        let gpa: f64 = tx.query_row(
            "SELECT gpa FROM students WHERE id = ?1",
            params![student_id],
            |r| r.get(0),
        )?;
        if gpa < min_gpa {
            let o = Outcome::GpaTooLow { required: min_gpa, actual: gpa };
            log_decision(&tx, student_id, section_id, &o)?;
            tx.commit()?;
            return Ok(o);
        }
    }

    // 4. Elective quota.
    if kind == "elective" {
        let quota: i64 = tx.query_row(
            "SELECT COALESCE(MAX(tp.quota), 0) FROM tag_plan tp
              WHERE tp.kind = 'elective'
                AND tp.tag_id IN (SELECT tag_id FROM student_tags WHERE student_id = ?1)",
            params![student_id],
            |r| r.get(0),
        )?;
        let used: i64 = tx.query_row(
            "SELECT COUNT(*) FROM enrollments WHERE student_id = ?1 AND kind = 'elective'",
            params![student_id],
            |r| r.get(0),
        )?;
        if quota > 0 && used >= quota {
            let o = Outcome::QuotaExceeded { quota };
            log_decision(&tx, student_id, section_id, &o)?;
            tx.commit()?;
            return Ok(o);
        }
    }

    // 5. Timetable conflict against everything already held.
    let candidate = load_slot(&tx, section_id)?;
    let held = held_slots(&tx, student_id)?;
    if let Some((_, with_code)) = held.iter().find(|(slot, _)| candidate.0.overlaps(slot)) {
        let o = Outcome::TimeConflict { with_code: with_code.clone() };
        log_decision(&tx, student_id, section_id, &o)?;
        tx.commit()?;
        return Ok(o);
    }

    // 6. The seat. This UPDATE is the linearization point: of two concurrent
    //    attempts for the last seat, exactly one affects a row.
    let updated = tx.execute(
        "UPDATE sections SET taken = taken + 1
          WHERE id = ?1 AND taken < capacity",
        params![section_id],
    )?;
    if updated == 0 {
        log_decision(&tx, student_id, section_id, &Outcome::SoldOut)?;
        tx.commit()?;
        return Ok(Outcome::SoldOut);
    }

    // Insert. If the request_id collides (a retry that raced past step 2), the
    // UNIQUE constraint fires and the whole transaction rolls back, including
    // the seat increment -- so a retry can never consume two seats.
    let ins = tx.execute(
        "INSERT INTO enrollments (student_id, section_id, kind, request_id)
         VALUES (?1, ?2, ?3, ?4)",
        params![student_id, section_id, kind, request_id],
    );
    match ins {
        Ok(_) => {
            log_decision(&tx, student_id, section_id, &Outcome::Granted)?;
            tx.commit()?;
            Ok(Outcome::Granted)
        }
        Err(e) if is_unique_violation(&e) => {
            // Lost the race with an identical request; treat as idempotent.
            tx.rollback()?;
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

fn load_slot(conn: &Connection, section_id: i64) -> rusqlite::Result<(crate::temporal::Slot, String)> {
    conn.query_row(
        "SELECT sec.day, sec.period_lo, sec.period_hi, sec.week_mask, c.code
           FROM sections sec JOIN courses c ON c.id = sec.course_id
          WHERE sec.id = ?1",
        params![section_id],
        |r| {
            Ok((
                crate::temporal::Slot {
                    day: r.get(0)?,
                    period_lo: r.get(1)?,
                    period_hi: r.get(2)?,
                    week_mask: r.get::<_, i64>(3)? as u64,
                },
                r.get(4)?,
            ))
        },
    )
}

fn held_slots(conn: &Connection, student_id: i64) -> rusqlite::Result<Vec<(crate::temporal::Slot, String)>> {
    let mut stmt = conn.prepare_cached(
        "SELECT sec.day, sec.period_lo, sec.period_hi, sec.week_mask, c.code
           FROM enrollments e
           JOIN sections sec ON sec.id = e.section_id
           JOIN courses c ON c.id = sec.course_id
          WHERE e.student_id = ?1",
    )?;
    let rows = stmt
        .query_map(params![student_id], |r| {
            Ok((
                crate::temporal::Slot {
                    day: r.get(0)?,
                    period_lo: r.get(1)?,
                    period_hi: r.get(2)?,
                    week_mask: r.get::<_, i64>(3)? as u64,
                },
                r.get(4)?,
            ))
        })?
        .collect::<Result<Vec<_>, _>>()?;
    Ok(rows)
}

fn log_decision(conn: &Connection, student_id: i64, section_id: i64, o: &Outcome) -> rusqlite::Result<()> {
    conn.execute(
        "INSERT INTO decisions (student_id, section_id, outcome, reason) VALUES (?1, ?2, ?3, ?4)",
        params![student_id, section_id, o.as_str(), o.message()],
    )?;
    Ok(())
}

/// Drop an enrollment and return the seat.
pub fn drop_enrollment(conn: &mut Connection, student_id: i64, section_id: i64) -> rusqlite::Result<bool> {
    let tx = conn.transaction()?;
    let n = tx.execute(
        "DELETE FROM enrollments WHERE student_id = ?1 AND section_id = ?2",
        params![student_id, section_id],
    )?;
    if n > 0 {
        tx.execute(
            "UPDATE sections SET taken = taken - 1 WHERE id = ?1 AND taken > 0",
            params![section_id],
        )?;
        tx.execute(
            "INSERT INTO decisions (student_id, section_id, outcome, reason)
             VALUES (?1, ?2, 'dropped', 'Dropped by student; seat returned.')",
            params![student_id, section_id],
        )?;
    }
    tx.commit()?;
    Ok(n > 0)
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
