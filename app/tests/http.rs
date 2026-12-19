//! End-to-end HTTP integration tests against the real Axum router.
//!
//! Uses an in-memory/temp SQLite database and an ephemeral loopback port so no
//! external crates or network access are required.

use std::sync::Arc;
use tokio::io::{AsyncReadExt, AsyncWriteExt};
use tokio::net::{TcpListener, TcpStream};

use course_select::{db, routes, seed, session};

struct TestServer {
    addr: String,
    _db_path: std::path::PathBuf,
}

impl Drop for TestServer {
    fn drop(&mut self) {
        let _ = std::fs::remove_file(&self._db_path);
        let _ = std::fs::remove_file(format!("{}-wal", self._db_path.display()));
        let _ = std::fs::remove_file(format!("{}-shm", self._db_path.display()));
    }
}

async fn spawn_server(name: &str) -> TestServer {
    let db_path = std::env::temp_dir().join(format!(
        "course_select_test_{name}_{}_{}.db",
        std::process::id(),
        uuid::Uuid::new_v4()
    ));
    let database = db::open(db_path.to_str().unwrap()).expect("open db");
    {
        let mut conn = database.lock().unwrap();
        seed::seed(&mut conn).expect("seed db");
    }
    let state = Arc::new(routes::AppState {
        db: database,
        sessions: session::Sessions::new(),
    });
    let app = routes::router(state);
    let listener = TcpListener::bind("127.0.0.1:0").await.expect("bind");
    let addr = listener.local_addr().unwrap().to_string();
    tokio::spawn(async move {
        let _ = axum::serve(listener, app).await;
    });
    TestServer { addr, _db_path: db_path }
}

struct Resp {
    status: u16,
    headers: Vec<(String, String)>,
    body: String,
}

impl Resp {
    fn header(&self, name: &str) -> Option<&str> {
        let lower = name.to_ascii_lowercase();
        self.headers
            .iter()
            .find(|(k, _)| k.to_ascii_lowercase() == lower)
            .map(|(_, v)| v.as_str())
    }

    fn cookie_pair(&self) -> Option<String> {
        let set_cookie = self.header("set-cookie")?;
        Some(set_cookie.split(';').next()?.trim().to_string())
    }
}

async fn request(addr: &str, method: &str, path: &str, cookie: Option<&str>, form_body: Option<&str>) -> Resp {
    let mut stream = TcpStream::connect(addr).await.expect("connect");
    let body = form_body.unwrap_or("");
    let mut req = format!(
        "{method} {path} HTTP/1.1\r\nHost: {addr}\r\nConnection: close\r\n"
    );
    if let Some(c) = cookie {
        req.push_str(&format!("Cookie: {c}\r\n"));
    }
    if form_body.is_some() {
        req.push_str("Content-Type: application/x-www-form-urlencoded\r\n");
        req.push_str(&format!("Content-Length: {}\r\n", body.len()));
    }
    req.push_str("\r\n");
    req.push_str(body);
    stream.write_all(req.as_bytes()).await.expect("write");

    let mut raw = String::new();
    stream.read_to_string(&mut raw).await.expect("read");
    let (head, resp_body) = raw.split_once("\r\n\r\n").expect("http split");
    let mut lines = head.lines();
    let status_line = lines.next().expect("status line");
    let status: u16 = status_line.split_whitespace().nth(1).unwrap().parse().unwrap();
    let mut headers = Vec::new();
    for line in lines {
        if let Some((k, v)) = line.split_once(':') {
            headers.push((k.trim().to_string(), v.trim().to_string()));
        }
    }
    Resp { status, headers, body: resp_body.to_string() }
}

fn urlencode(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for b in s.bytes() {
        match b {
            b'A'..=b'Z' | b'a'..=b'z' | b'0'..=b'9' | b'-' | b'_' | b'.' | b'~' => out.push(b as char),
            b' ' => out.push('+'),
            _ => out.push_str(&format!("%{:02X}", b)),
        }
    }
    out
}

async fn login(addr: &str, username: &str, password: &str) -> (Resp, String) {
    let body = format!("username={}&password={}", urlencode(username), urlencode(password));
    let r = request(addr, "POST", "/login", None, Some(&body)).await;
    let cookie = r.cookie_pair().unwrap_or_default();
    (r, cookie)
}

#[tokio::test]
async fn unauthenticated_redirects_to_login() {
    let srv = spawn_server("unauth").await;
    for path in ["/", "/student", "/admin"] {
        let r = request(&srv.addr, "GET", path, None, None).await;
        assert_eq!(r.status, 303, "path={path}");
        assert_eq!(r.header("location"), Some("/login"));
    }
}

#[tokio::test]
async fn student_cannot_access_admin() {
    let srv = spawn_server("rbac").await;
    let (lr, cookie) = login(&srv.addr, "alice", "student123").await;
    assert_eq!(lr.status, 303);
    assert_eq!(lr.header("location"), Some("/student"));

    let r = request(&srv.addr, "GET", "/admin", Some(&cookie), None).await;
    assert_eq!(r.status, 303);
    assert_eq!(r.header("location"), Some("/login"));
}

#[tokio::test]
async fn student_enroll_flash_drop_and_reenroll() {
    let srv = spawn_server("enroll_flow").await;
    let (_lr, cookie) = login(&srv.addr, "alice", "student123").await;

    // Student page renders Alice's cohort courses.
    let home = request(&srv.addr, "GET", "/student", Some(&cookie), None).await;
    assert_eq!(home.status, 200);
    assert!(home.body.contains("CS101"));
    assert!(home.body.contains("CS-2024-A"));

    // Enroll in section 1 (CS101 required).
    let en = request(&srv.addr, "POST", "/enroll", Some(&cookie), Some("section_id=1")).await;
    assert_eq!(en.status, 303);
    assert_eq!(en.header("location"), Some("/student"));

    // Flash message survives the redirect.
    let after_en = request(&srv.addr, "GET", "/student", Some(&cookie), None).await;
    assert_eq!(after_en.status, 200);
    assert!(after_en.body.contains("Enrolled successfully."));
    assert!(after_en.body.contains("Enrolled"));

    // Flash is one-shot (gone on second GET).
    let after_reload = request(&srv.addr, "GET", "/student", Some(&cookie), None).await;
    assert!(!after_reload.body.contains("Enrolled successfully."));

    // Drop section 1.
    let dr = request(&srv.addr, "POST", "/drop", Some(&cookie), Some("section_id=1")).await;
    assert_eq!(dr.status, 303);
    let after_dr = request(&srv.addr, "GET", "/student", Some(&cookie), None).await;
    assert!(after_dr.body.contains("Dropped. The seat has been returned."));

    // Re-enroll in section 1 (same request_id pattern must work after drop).
    let re = request(&srv.addr, "POST", "/enroll", Some(&cookie), Some("section_id=1")).await;
    assert_eq!(re.status, 303);
    let after_re = request(&srv.addr, "GET", "/student", Some(&cookie), None).await;
    assert!(after_re.body.contains("Enrolled successfully."));
}

#[tokio::test]
async fn elective_gpa_gate_and_quota_enforced() {
    let srv = spawn_server("gpa_quota").await;

    // Dave has GPA 2.40; PH101 (section 7) is in Cohort A? Move Dave to Cohort A via admin.
    let (_alr, admin_cookie) = login(&srv.addr, "admin", "admin123").await;
    let _ = request(&srv.addr, "POST", "/admin/student/4/tag", Some(&admin_cookie), Some("tag_id=1")).await;

    let (_dlr, dave_cookie) = login(&srv.addr, "dave", "student123").await;
    // Try PH101 (section 7, min_gpa 3.0) with GPA 2.40 -> rejected.
    let r = request(&srv.addr, "POST", "/enroll", Some(&dave_cookie), Some("section_id=7")).await;
    assert_eq!(r.status, 303);
    let page = request(&srv.addr, "GET", "/student", Some(&dave_cookie), None).await;
    assert!(page.body.contains("requires a GPA of 3.00"));

    // Alice (GPA 4.20) takes EN101 (section 6, elective quota=1) -> granted.
    let (_al, alice_cookie) = login(&srv.addr, "alice", "student123").await;
    let _ = request(&srv.addr, "POST", "/enroll", Some(&alice_cookie), Some("section_id=6")).await;
    let p1 = request(&srv.addr, "GET", "/student", Some(&alice_cookie), None).await;
    assert!(p1.body.contains("Enrolled successfully."));

    // Alice tries PH101 (second elective, quota is 1) -> quota exceeded.
    let _ = request(&srv.addr, "POST", "/enroll", Some(&alice_cookie), Some("section_id=7")).await;
    let p2 = request(&srv.addr, "GET", "/student", Some(&alice_cookie), None).await;
    assert!(p2.body.contains("already used all 1 elective slots"));
}

#[tokio::test]
async fn admin_batch_import_is_atomic() {
    let srv = spawn_server("batch").await;
    let (_lr, admin_cookie) = login(&srv.addr, "admin", "admin123").await;

    // Invalid batch (second line malformed) must reject everything.
    let bad = "CS999 | Temp Course | 3 | Dr. Test | 30 | Room 9 | Mon | 3-4 | 1-16 | required | 0 | 0\nnot valid";
    let body = format!("lines={}", urlencode(bad));
    let r = request(&srv.addr, "POST", "/admin/tag/1/plan/batch", Some(&admin_cookie), Some(&body)).await;
    assert_eq!(r.status, 303);
    let plan = request(&srv.addr, "GET", "/admin/tag/1", Some(&admin_cookie), None).await;
    assert!(plan.body.contains("Batch rejected (no changes made)"));
    assert!(!plan.body.contains("CS999"));

    // Valid batch imports both sections.
    let good = "# comment\nCS301 | Operating Systems | 4 | Dr. Ada | 50 | Hall C | Wed | 1-2 | 1-16 | required | 0 | 0\nCS302 | Compilers | 3 | Prof. Hopper | 40 | Lab 3 | Fri | 5-6 | 1-16 even | elective | 2 | 3.5";
    let body = format!("lines={}", urlencode(good));
    let r = request(&srv.addr, "POST", "/admin/tag/1/plan/batch", Some(&admin_cookie), Some(&body)).await;
    assert_eq!(r.status, 303);
    let plan = request(&srv.addr, "GET", "/admin/tag/1", Some(&admin_cookie), None).await;
    assert!(plan.body.contains("Imported 2 section(s)"));
    assert!(plan.body.contains("CS301"));
    assert!(plan.body.contains("CS302"));
    assert!(plan.body.contains("3.50"));

    // Admin overview shows Time column, invariant OK, and batch-imported sections.
    let admin = request(&srv.addr, "GET", "/admin", Some(&admin_cookie), None).await;
    assert_eq!(admin.status, 200);
    assert!(admin.body.contains("Seat invariant OK"));
    assert!(admin.body.contains("Wed 1-2"));
    assert!(admin.body.contains("CS301"));
}

#[tokio::test]
async fn admin_can_remove_student_from_cohort() {
    let srv = spawn_server("remove_tag").await;
    let (_lr, admin_cookie) = login(&srv.addr, "admin", "admin123").await;

    // Remove Alice (student 1) from cohort 1 (CS-2024-A).
    let r = request(&srv.addr, "POST", "/admin/student/1/tag/remove", Some(&admin_cookie), Some("tag_id=1")).await;
    assert_eq!(r.status, 303);
    let admin = request(&srv.addr, "GET", "/admin", Some(&admin_cookie), None).await;
    assert!(admin.body.contains("Student removed from the cohort."));

    // Alice should no longer see CS101.
    let (_alr, alice_cookie) = login(&srv.addr, "alice", "student123").await;
    let home = request(&srv.addr, "GET", "/student", Some(&alice_cookie), None).await;
    assert!(!home.body.contains("CS101"));
}
