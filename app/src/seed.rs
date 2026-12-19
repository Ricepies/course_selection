//! Demo seed data.
//!
//! Creates a small but realistic dataset: two cohorts, a shared course
//! catalogue, sections with genuinely different week patterns (so the mask logic
//! is exercised), and some deliberate conflicts so the timetable check has
//! something to reject.

use crate::auth;
use crate::temporal::week_mask;
use rusqlite::{params, Connection};

pub fn seed(conn: &mut Connection) -> rusqlite::Result<()> {
    let n: i64 = conn.query_row("SELECT COUNT(*) FROM users", [], |r| r.get(0))?;
    if n > 0 {
        return Ok(()); // already seeded
    }

    let tx = conn.transaction()?;

    // ---- users ----
    let admin_pw = auth::hash("admin123");
    let stu_pw = auth::hash("student123");

    tx.execute(
        "INSERT INTO users (username, pw_hash, role, display_name) VALUES ('admin', ?1, 'admin', 'Registrar')",
        params![admin_pw],
    )?;

    let students = [
        ("alice", "Alice Chen", "2024001", 4.20),
        ("bob", "Bob Martins", "2024002", 3.10),
        ("carol", "Carol Ng", "2024003", 4.80),
        ("dave", "Dave Okafor", "2024004", 2.40),
    ];
    for (user, name, no, gpa) in students {
        tx.execute(
            "INSERT INTO users (username, pw_hash, role, display_name) VALUES (?1, ?2, 'student', ?3)",
            params![user, stu_pw, name],
        )?;
        let uid = tx.last_insert_rowid();
        tx.execute(
            "INSERT INTO students (user_id, student_no, gpa) VALUES (?1, ?2, ?3)",
            params![uid, no, gpa],
        )?;
    }

    // ---- cohorts ----
    tx.execute("INSERT INTO tags (name, description) VALUES ('CS-2024-A', 'Computer Science, year 1, group A')", [])?;
    let tag_a = tx.last_insert_rowid();
    tx.execute("INSERT INTO tags (name, description) VALUES ('CS-2024-B', 'Computer Science, year 1, group B')", [])?;
    let tag_b = tx.last_insert_rowid();

    // alice, bob -> A ; carol, dave -> B
    let ids: Vec<i64> = {
        let mut stmt = tx.prepare("SELECT id FROM students ORDER BY id")?;
        let v = stmt.query_map([], |r| r.get(0))?.collect::<Result<Vec<_>, _>>()?;
        v
    };
    for (i, sid) in ids.iter().enumerate() {
        let tag = if i < 2 { tag_a } else { tag_b };
        tx.execute("INSERT INTO student_tags (student_id, tag_id) VALUES (?1, ?2)", params![sid, tag])?;
    }

    // ---- catalogue ----
    let courses = [
        ("CS101", "Programming Fundamentals", 4),
        ("CS102", "Discrete Mathematics", 3),
        ("CS103", "Computer Systems", 3),
        ("MA101", "Calculus I", 4),
        ("EN101", "Academic Writing", 2),
        ("PH101", "Physics for Computing", 3),
    ];
    let mut course_id = std::collections::HashMap::new();
    for (code, title, credits) in courses {
        tx.execute(
            "INSERT INTO courses (code, title, credits) VALUES (?1, ?2, ?3)",
            params![code, title, credits],
        )?;
        course_id.insert(code, tx.last_insert_rowid());
    }

    let teachers = ["Dr. Ada", "Prof. Hopper", "Dr. Turing", "Prof. Knuth"];
    let mut teacher_id = std::collections::HashMap::new();
    for t in teachers {
        tx.execute("INSERT INTO teachers (name) VALUES (?1)", params![t])?;
        teacher_id.insert(t, tx.last_insert_rowid());
    }

    // ---- sections ----
    // (code, teacher, capacity, room, day, plo, phi, week_lo, week_hi, odd, even)
    // Deliberate design: CS101-A and CS101-B are at the SAME time, so a student
    // cannot take both -- that is a real constraint, not a bug.
    #[allow(clippy::type_complexity)]
    let sections: Vec<(&str, &str, i64, &str, i64, i64, i64, i64, i64, bool, bool)> = vec![
        ("CS101", "Dr. Ada",     60, "Hall A",   0, 1, 2, 1, 16, true,  true),
        ("CS101", "Prof. Hopper",40, "Hall B",   0, 1, 2, 1, 16, true,  true), // clashes with above
        ("CS102", "Dr. Turing",  50, "Room 204", 1, 1, 2, 1, 16, true,  false), // odd weeks only
        ("CS103", "Prof. Knuth", 45, "Lab 1",    2, 3, 4, 1, 16, false, true),  // even weeks only
        ("MA101", "Dr. Ada",     80, "Hall A",   1, 3, 4, 1, 16, true,  true),
        ("EN101", "Prof. Hopper",30, "Room 101", 3, 5, 6, 1, 8,  true,  true),  // first half of term
        ("PH101", "Dr. Turing",  40, "Lab 2",    4, 1, 2, 9, 16, true,  true),  // second half of term
        ("CS102", "Prof. Knuth", 50, "Room 205", 2, 5, 6, 1, 16, true,  true),
    ];

    let mut section_ids: Vec<(String, i64)> = Vec::new();
    for (code, teacher, cap, room, day, plo, phi, wlo, whi, odd, even) in sections {
        let mask = week_mask(wlo as u32, whi as u32, odd, even) as i64;
        tx.execute(
            "INSERT INTO sections (course_id, teacher_id, capacity, location, day, period_lo,
                                   period_hi, week_lo, week_hi, weeks_odd, weeks_even, week_mask)
             VALUES (?1,?2,?3,?4,?5,?6,?7,?8,?9,?10,?11,?12)",
            params![
                course_id[code], teacher_id[teacher], cap, room, day, plo, phi,
                wlo, whi, odd as i64, even as i64, mask
            ],
        )?;
        section_ids.push((code.to_string(), tx.last_insert_rowid()));
    }

    // ---- plans ----
    // Cohort A: CS101 required (Hall A), CS102 required (Turing), MA101 required,
    //           plus two electives with a quota of 1.
    // Cohort B: same compulsory spine but the other CS101 teacher, so the two
    //           cohorts genuinely differ.
    let find = |code: &str, idx: usize| -> i64 {
        section_ids.iter().filter(|(c, _)| c == code).map(|(_, id)| *id).nth(idx).unwrap()
    };

    let plan_a = [
        (find("CS101", 0), "required", 0i64, 0.0f64),
        (find("CS102", 0), "required", 0, 0.0),
        (find("MA101", 0), "required", 0, 0.0),
        (find("EN101", 0), "elective", 1, 0.0),
        (find("PH101", 0), "elective", 1, 3.0), // needs GPA >= 3.0
    ];
    for (sec, kind, quota, min_gpa) in plan_a {
        tx.execute(
            "INSERT INTO tag_plan (tag_id, section_id, kind, quota, min_gpa) VALUES (?1,?2,?3,?4,?5)",
            params![tag_a, sec, kind, quota, min_gpa],
        )?;
    }

    let plan_b = [
        (find("CS101", 1), "required", 0i64, 0.0f64),
        (find("CS102", 1), "required", 0, 0.0),
        (find("CS103", 0), "required", 0, 0.0),
        (find("MA101", 0), "elective", 1, 0.0),
        (find("EN101", 0), "elective", 1, 0.0),
    ];
    for (sec, kind, quota, min_gpa) in plan_b {
        tx.execute(
            "INSERT INTO tag_plan (tag_id, section_id, kind, quota, min_gpa) VALUES (?1,?2,?3,?4,?5)",
            params![tag_b, sec, kind, quota, min_gpa],
        )?;
    }

    tx.commit()?;
    Ok(())
}
