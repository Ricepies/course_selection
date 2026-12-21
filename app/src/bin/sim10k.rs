//! Realistic 10k-student HTTP simulation harness.
//!
//! Two subcommands:
//!   sim10k seed --db <path> --students 10000 --sections 50 --cap 250 [--hot]
//!     Creates a fresh SQLite DB with N students, cohorts, courses, and sections.
//!     Reuses one Argon2id hash so seeding 10k students takes < 1 second.
//!
//!   sim10k run --addr 127.0.0.1:8080 --db <path> --students 10000 --window-ms 5000
//!              --mode post-only|follow-redirect|api [--hot] [--concurrency 256]
//!     Logs all N students in before T=0 (reporting login throughput/latency),
//!     then schedules each student to elect one course at a uniformly random
//!     timestamp in [0, window_ms]. Reports latency percentiles, throughput,
//!     outcome counts, and verifies the database seat-count invariant.

use std::collections::HashMap;
use std::sync::Arc;
use std::time::{Duration, Instant};

use course_select::{auth, db, temporal};
use rand::Rng;
use rusqlite::params;
use tokio::io::{AsyncReadExt, AsyncWriteExt};
use tokio::net::TcpStream;
use tokio::sync::{Mutex, Semaphore};

const DEMO_PW: &str = "student123";

#[derive(Clone, Debug)]
struct Config {
    subcmd: String,
    db_path: String,
    addr: String,
    students: usize,
    sections: usize,
    cap: i64,
    window_ms: u64,
    mode: String,
    hot: bool,
    login_concurrency: usize,
    concurrency: usize,
    keepalive: bool,
    server_pid: Option<u32>,
}

fn parse_args() -> Config {
    let args: Vec<String> = std::env::args().collect();
    let subcmd = args.get(1).cloned().unwrap_or_else(|| "help".into());
    let mut cfg = Config {
        subcmd,
        db_path: "sim10k.db".into(),
        addr: "127.0.0.1:18080".into(),
        students: 10_000,
        sections: 50,
        cap: 250,
        window_ms: 5_000,
        mode: "post-only".into(),
        hot: false,
        login_concurrency: 64,
        concurrency: 128,
        keepalive: false,
        server_pid: None,
    };
    let mut i = 2;
    while i < args.len() {
        match args[i].as_str() {
            "--db" => { i += 1; cfg.db_path = args[i].clone(); }
            "--addr" => { i += 1; cfg.addr = args[i].clone(); }
            "--students" => { i += 1; cfg.students = args[i].parse().unwrap(); }
            "--sections" => { i += 1; cfg.sections = args[i].parse().unwrap(); }
            "--cap" => { i += 1; cfg.cap = args[i].parse().unwrap(); }
            "--window-ms" => { i += 1; cfg.window_ms = args[i].parse().unwrap(); }
            "--mode" => { i += 1; cfg.mode = args[i].clone(); }
            "--hot" => { cfg.hot = true; }
            "--login-concurrency" => { i += 1; cfg.login_concurrency = args[i].parse().unwrap(); }
            "--concurrency" => { i += 1; cfg.concurrency = args[i].parse().unwrap(); }
            "--keepalive" => { cfg.keepalive = true; }
            "--server-pid" => { i += 1; cfg.server_pid = Some(args[i].parse().unwrap()); }
            other => {
                eprintln!("unknown flag: {other}");
                std::process::exit(2);
            }
        }
        i += 1;
    }
    cfg
}

fn seed_db(cfg: &Config) -> rusqlite::Result<()> {
    let _ = std::fs::remove_file(&cfg.db_path);
    let _ = std::fs::remove_file(format!("{}-wal", cfg.db_path));
    let _ = std::fs::remove_file(format!("{}-shm", cfg.db_path));

    let t0 = Instant::now();
    let database = db::open(&cfg.db_path)?;
    let mut conn = database.lock().unwrap();

    // Hash once and reuse across the 10k synthetic student accounts.
    let pw_hash = auth::hash(DEMO_PW);
    let admin_hash = auth::hash("admin123");

    let tx = conn.transaction()?;
    tx.execute(
        "INSERT INTO users (username, pw_hash, role, display_name) VALUES ('admin', ?1, 'admin', 'Registrar')",
        params![admin_hash],
    )?;

    // Single cohort so every student can see all elective sections.
    tx.execute(
        "INSERT INTO tags (name, description) VALUES ('SIM-ALL', 'Simulation cohort')",
        [],
    )?;
    let tag_id = tx.last_insert_rowid();

    tx.execute("INSERT INTO teachers (name) VALUES ('Dr. Sim')", [])?;
    let teacher_id = tx.last_insert_rowid();

    // Create elective sections spread across days/periods/weeks so they don't all clash.
    for s in 0..cfg.sections {
        let code = format!("SIM{:03}", s + 1);
        let title = format!("Simulation Elective {}", s + 1);
        tx.execute(
            "INSERT INTO courses (code, title, credits) VALUES (?1, ?2, 3)",
            params![code, title],
        )?;
        let cid = tx.last_insert_rowid();
        let day = (s % 7) as i64;
        let period_lo = ((s / 7) % 10 + 1) as i64;
        let period_hi = period_lo;
        let mask = temporal::week_mask(1, 16, true, true) as i64;
        tx.execute(
            "INSERT INTO sections (course_id, teacher_id, capacity, location, day,
                                   period_lo, period_hi, week_lo, week_hi,
                                   weeks_odd, weeks_even, week_mask)
             VALUES (?1, ?2, ?3, ?4, ?5, ?6, ?7, 1, 16, 1, 1, ?8)",
            params![cid, teacher_id, cfg.cap, format!("Room {}", s + 1), day, period_lo, period_hi, mask],
        )?;
        let sec_id = tx.last_insert_rowid();
        tx.execute(
            "INSERT INTO tag_plan (tag_id, section_id, kind, quota, min_gpa)
             VALUES (?1, ?2, 'elective', 5, 0.0)",
            params![tag_id, sec_id],
        )?;
    }

    {
        let mut ins_user = tx.prepare(
            "INSERT INTO users (username, pw_hash, role, display_name) VALUES (?1, ?2, 'student', ?3)",
        )?;
        let mut ins_student = tx.prepare(
            "INSERT INTO students (user_id, student_no, gpa) VALUES (?1, ?2, 4.0)",
        )?;
        let mut ins_tag = tx.prepare(
            "INSERT INTO student_tags (student_id, tag_id) VALUES (?1, ?2)",
        )?;
        for i in 0..cfg.students {
            let uname = format!("s{i:05}");
            let dname = format!("Student {i}");
            let sno = format!("S{i:05}");
            ins_user.execute(params![uname, pw_hash, dname])?;
            let uid = tx.last_insert_rowid();
            ins_student.execute(params![uid, sno])?;
            let sid = tx.last_insert_rowid();
            ins_tag.execute(params![sid, tag_id])?;
        }
    }

    tx.commit()?;
    println!(
        "seeded {} students, {} sections (cap={}) into {} in {:.2}s",
        cfg.students,
        cfg.sections,
        cfg.cap,
        cfg.db_path,
        t0.elapsed().as_secs_f64()
    );
    Ok(())
}

struct HttpResp {
    status: u16,
    set_cookie: Option<String>,
    location: Option<String>,
    body: String,
}

async fn http_req(
    addr: &str,
    method: &str,
    path: &str,
    cookie: Option<&str>,
    form_body: Option<&str>,
) -> std::io::Result<HttpResp> {
    let mut stream = TcpStream::connect(addr).await?;
    let body = form_body.unwrap_or("");
    let mut req = String::with_capacity(256 + body.len());
    req.push_str(&format!("{method} {path} HTTP/1.1\r\nHost: {addr}\r\nConnection: close\r\n"));
    if let Some(c) = cookie {
        req.push_str(&format!("Cookie: {c}\r\n"));
    }
    if form_body.is_some() {
        req.push_str("Content-Type: application/x-www-form-urlencoded\r\n");
        req.push_str(&format!("Content-Length: {}\r\n", body.len()));
    }
    req.push_str("\r\n");
    req.push_str(body);
    stream.write_all(req.as_bytes()).await?;

    let mut raw = Vec::with_capacity(4096);
    stream.read_to_end(&mut raw).await?;
    let text = String::from_utf8_lossy(&raw);
    let Some((head, resp_body)) = text.split_once("\r\n\r\n") else {
        return Err(std::io::Error::new(std::io::ErrorKind::InvalidData, "bad http"));
    };
    let mut lines = head.lines();
    let status_line = lines.next().unwrap_or("");
    let status: u16 = status_line
        .split_whitespace()
        .nth(1)
        .and_then(|s| s.parse().ok())
        .unwrap_or(0);
    let mut set_cookie = None;
    let mut location = None;
    for line in lines {
        if let Some((k, v)) = line.split_once(':') {
            if k.eq_ignore_ascii_case("set-cookie") {
                set_cookie = v.trim().split(';').next().map(|s| s.trim().to_string());
            } else if k.eq_ignore_ascii_case("location") {
                location = Some(v.trim().to_string());
            }
        }
    }
    Ok(HttpResp {
        status,
        set_cookie,
        location,
        body: resp_body.to_string(),
    })
}

fn percentile(sorted: &[f64], p: f64) -> f64 {
    if sorted.is_empty() {
        return 0.0;
    }
    let idx = ((sorted.len() - 1) as f64 * p).round() as usize;
    sorted[idx.min(sorted.len() - 1)]
}

fn print_latency(label: &str, lats_ms: &mut [f64]) {
    lats_ms.sort_by(|a, b| a.partial_cmp(b).unwrap());
    let sum: f64 = lats_ms.iter().sum();
    let mean = if lats_ms.is_empty() { 0.0 } else { sum / lats_ms.len() as f64 };
    println!(
        "{label}: n={} min={:.2}ms p50={:.2}ms p90={:.2}ms p95={:.2}ms p99={:.2}ms p99.9={:.2}ms max={:.2}ms mean={:.2}ms",
        lats_ms.len(),
        lats_ms.first().copied().unwrap_or(0.0),
        percentile(lats_ms, 0.50),
        percentile(lats_ms, 0.90),
        percentile(lats_ms, 0.95),
        percentile(lats_ms, 0.99),
        percentile(lats_ms, 0.999),
        lats_ms.last().copied().unwrap_or(0.0),
        mean,
    );
}

fn read_proc_rss_and_cpu(pid: u32) -> Option<(u64, u64, f64)> {
    // (VmRSS_kB, VmHWM_kB, cpu_seconds)
    let status = std::fs::read_to_string(format!("/proc/{pid}/status")).ok()?;
    let mut vm_rss = 0u64;
    let mut vm_hwm = 0u64;
    for line in status.lines() {
        if let Some(rest) = line.strip_prefix("VmRSS:") {
            vm_rss = rest.split_whitespace().next()?.parse().ok()?;
        } else if let Some(rest) = line.strip_prefix("VmHWM:") {
            vm_hwm = rest.split_whitespace().next()?.parse().ok()?;
        }
    }
    let stat = std::fs::read_to_string(format!("/proc/{pid}/stat")).ok()?;
    let rparen = stat.rfind(')')?;
    let fields: Vec<&str> = stat[rparen + 2..].split_whitespace().collect();
    // utime is field 11, stime is field 12 after ')'
    let utime: u64 = fields.get(11)?.parse().ok()?;
    let stime: u64 = fields.get(12)?.parse().ok()?;
    // Linux USER_HZ is typically 100
    let cpu_sec = (utime + stime) as f64 / 100.0;
    Some((vm_rss, vm_hwm, cpu_sec))
}

#[derive(Clone, Copy, Default)]
struct ProcIo {
    rchar: u64,
    wchar: u64,
    syscr: u64,
    syscw: u64,
    read_bytes: u64,
    write_bytes: u64,
}

fn read_proc_io(pid: u32) -> Option<ProcIo> {
    let text = std::fs::read_to_string(format!("/proc/{pid}/io")).ok()?;
    let mut io = ProcIo::default();
    for line in text.lines() {
        let mut it = line.split_whitespace();
        let key = it.next()?;
        let val: u64 = it.next()?.parse().ok()?;
        match key {
            "rchar:" => io.rchar = val,
            "wchar:" => io.wchar = val,
            "syscr:" => io.syscr = val,
            "syscw:" => io.syscw = val,
            "read_bytes:" => io.read_bytes = val,
            "write_bytes:" => io.write_bytes = val,
            _ => {}
        }
    }
    Some(io)
}

/// Send one HTTP/1.1 POST /enroll over an existing keep-alive TCP stream.
async fn http_post_keepalive(
    stream: &mut TcpStream,
    addr: &str,
    cookie: &str,
    body: &str,
) -> std::io::Result<u16> {
    let req = format!(
        "POST /enroll HTTP/1.1\r\nHost: {addr}\r\nCookie: {cookie}\r\nContent-Type: application/x-www-form-urlencoded\r\nContent-Length: {}\r\nConnection: keep-alive\r\n\r\n{body}",
        body.len()
    );
    stream.write_all(req.as_bytes()).await?;

    let mut buf = [0u8; 4096];
    let mut filled = 0usize;
    loop {
        let n = stream.read(&mut buf[filled..]).await?;
        if n == 0 {
            return Err(std::io::Error::new(std::io::ErrorKind::UnexpectedEof, "eof"));
        }
        filled += n;
        if let Some(pos) = buf[..filled].windows(4).position(|w| w == b"\r\n\r\n") {
            let head = std::str::from_utf8(&buf[..pos]).unwrap_or("");
            let status: u16 = head
                .lines()
                .next()
                .unwrap_or("")
                .split_whitespace()
                .nth(1)
                .and_then(|s| s.parse().ok())
                .unwrap_or(0);
            // Drain Content-Length bytes if present (Axum 303 usually has 0).
            let mut cl = 0usize;
            for line in head.lines() {
                if let Some((k, v)) = line.split_once(':') {
                    if k.eq_ignore_ascii_case("content-length") {
                        cl = v.trim().parse().unwrap_or(0);
                    }
                }
            }
            let body_have = filled - (pos + 4);
            let mut remaining = cl.saturating_sub(body_have);
            while remaining > 0 {
                let mut tmp = [0u8; 1024];
                let to_read = remaining.min(tmp.len());
                let rn = stream.read(&mut tmp[..to_read]).await?;
                if rn == 0 {
                    break;
                }
                remaining -= rn;
            }
            return Ok(status);
        }
        if filled == buf.len() {
            return Err(std::io::Error::new(std::io::ErrorKind::InvalidData, "header too large"));
        }
    }
}

async fn run_max(cfg: &Config) {
    let h = http_req(&cfg.addr, "GET", "/healthz", None, None)
        .await
        .expect("server /healthz unreachable");
    assert_eq!(h.status, 200);

    // 1. Pre-login all N students.
    println!("=== Phase 1: Logging in {} students (concurrency={}) ===", cfg.students, cfg.login_concurrency);
    let login_t0 = Instant::now();
    let sem = Arc::new(Semaphore::new(cfg.login_concurrency));
    let cookies = Arc::new(Mutex::new(Vec::<String>::with_capacity(cfg.students)));
    let mut login_handles = Vec::with_capacity(cfg.students);
    for i in 0..cfg.students {
        let addr = cfg.addr.clone();
        let sem = sem.clone();
        let cookies = cookies.clone();
        login_handles.push(tokio::spawn(async move {
            let _permit = sem.acquire().await.unwrap();
            let body = format!("username=s{i:05}&password={DEMO_PW}");
            if let Ok(r) = http_req(&addr, "POST", "/login", None, Some(&body)).await {
                if r.status == 303 {
                    if let Some(c) = r.set_cookie {
                        cookies.lock().await.push(c);
                    }
                }
            }
        }));
    }
    for h in login_handles {
        h.await.unwrap();
    }
    let cookies = Arc::try_unwrap(cookies).unwrap().into_inner();
    assert_eq!(cookies.len(), cfg.students, "not all students logged in");
    println!(
        "login done: {} students in {:.2}s ({:.1} logins/s)",
        cookies.len(),
        login_t0.elapsed().as_secs_f64(),
        cookies.len() as f64 / login_t0.elapsed().as_secs_f64()
    );

    // 2. Partition work across `concurrency` workers (each keeps a TCP socket open if --keepalive).
    let mut rng = rand::thread_rng();
    let section_count = if cfg.hot { 10.min(cfg.sections) } else { cfg.sections };
    let jobs: Vec<(String, i64)> = cookies
        .into_iter()
        .map(|c| (c, rng.gen_range(1..=(section_count as i64))))
        .collect();
    let workers = cfg.concurrency.max(1).min(jobs.len());
    let chunk_size = (jobs.len() + workers - 1) / workers;

    let before_proc = cfg.server_pid.and_then(read_proc_rss_and_cpu);
    let before_io = cfg.server_pid.and_then(read_proc_io);

    println!(
        "=== Phase 2: MAX THROUGHPUT ({} students, workers={}, keepalive={}, hot={}) ===",
        jobs.len(),
        workers,
        cfg.keepalive,
        cfg.hot
    );

    let t0 = Instant::now();
    let mut handles = Vec::with_capacity(workers);
    let mut jobs_iter = jobs.into_iter();
    for _ in 0..workers {
        let slice: Vec<(String, i64)> = jobs_iter.by_ref().take(chunk_size).collect();
        if slice.is_empty() {
            continue;
        }
        let addr = cfg.addr.clone();
        let keepalive = cfg.keepalive;
        handles.push(tokio::spawn(async move {
            let mut lats = Vec::with_capacity(slice.len());
            let mut ok = 0usize;
            let mut err = 0usize;
            let mut conn: Option<TcpStream> = None;
            for (cookie, sec_id) in slice {
                let body = format!("section_id={sec_id}");
                let rt0 = Instant::now();
                let res = if keepalive {
                    if conn.is_none() {
                        conn = TcpStream::connect(&addr).await.ok();
                    }
                    if let Some(stream) = conn.as_mut() {
                        match http_post_keepalive(stream, &addr, &cookie, &body).await {
                            Ok(st) => Ok(st),
                            Err(e) => {
                                conn = None;
                                Err(e)
                            }
                        }
                    } else {
                        Err(std::io::Error::new(std::io::ErrorKind::ConnectionRefused, "connect failed"))
                    }
                } else {
                    http_req(&addr, "POST", "/enroll", Some(&cookie), Some(&body))
                        .await
                        .map(|r| r.status)
                };
                match res {
                    Ok(303) => {
                        ok += 1;
                        lats.push(rt0.elapsed().as_secs_f64() * 1000.0);
                    }
                    _ => err += 1,
                }
            }
            (ok, err, lats)
        }));
    }

    let mut total_ok = 0usize;
    let mut total_err = 0usize;
    let mut all_lats = Vec::with_capacity(cfg.students);
    for h in handles {
        let (ok, err, mut lats) = h.await.unwrap();
        total_ok += ok;
        total_err += err;
        all_lats.append(&mut lats);
    }
    let dur = t0.elapsed().as_secs_f64();

    let after_proc = cfg.server_pid.and_then(read_proc_rss_and_cpu);
    let after_io = cfg.server_pid.and_then(read_proc_io);

    println!(
        "MAX wave done: ok={total_ok}/{} err={total_err} elapsed={dur:.3}s MAX_THROUGHPUT={:.1} req/s",
        cfg.students,
        total_ok as f64 / dur
    );
    print_latency("enroll_latency", &mut all_lats);

    if let (Some((_, _, c0)), Some((r1, h1, c1))) = (before_proc, after_proc) {
        let cpu = c1 - c0;
        println!(
            "CPU/RAM: cpu_used={cpu:.2}s ({:.1}% of 1 core, {:.1}% of 8 cores) rss={:.1}MB peak_rss={:.1}MB",
            cpu / dur * 100.0,
            cpu / dur / 8.0 * 100.0,
            r1 as f64 / 1024.0,
            h1 as f64 / 1024.0,
        );
    }
    if let (Some(i0), Some(i1)) = (before_io, after_io) {
        let dr = (i1.rchar - i0.rchar) as f64 / 1024.0 / 1024.0;
        let dw = (i1.wchar - i0.wchar) as f64 / 1024.0 / 1024.0;
        let pr = (i1.read_bytes - i0.read_bytes) as f64 / 1024.0 / 1024.0;
        let pw = (i1.write_bytes - i0.write_bytes) as f64 / 1024.0 / 1024.0;
        let sr = i1.syscr - i0.syscr;
        let sw = i1.syscw - i0.syscw;
        println!(
            "DISK IO: vfs_read={dr:.2}MB vfs_write={dw:.2}MB ({:.1}MB/s) phys_read={pr:.2}MB phys_write={pw:.2}MB ({:.1}MB/s) syscr={sr} syscw={sw} ({:.0} writes/s)",
            dw / dur,
            pw / dur,
            sw as f64 / dur
        );
    }

    let conn = rusqlite::Connection::open(&cfg.db_path).expect("open db for audit");
    let bad = db::check_invariant(&conn).expect("check invariant");
    assert!(bad.is_empty(), "SEAT INVARIANT VIOLATED: {bad:?}");
    let total_enrollments: i64 = conn
        .query_row("SELECT COUNT(*) FROM enrollments", [], |r| r.get(0))
        .unwrap();
    let total_taken: i64 = conn
        .query_row("SELECT SUM(taken) FROM sections", [], |r| r.get(0))
        .unwrap();
    assert_eq!(total_enrollments, total_taken);
    let mut stmt = conn
        .prepare("SELECT outcome, COUNT(*) FROM decisions GROUP BY outcome ORDER BY COUNT(*) DESC")
        .unwrap();
    let outcomes: Vec<(String, i64)> = stmt
        .query_map([], |r| Ok((r.get(0)?, r.get(1)?)))
        .unwrap()
        .collect::<Result<Vec<_>, _>>()
        .unwrap();
    println!("decisions: {:?}", outcomes);
    println!("db audit: total_enrollments={total_enrollments} total_taken={total_taken} oversold=0 invariant_violations=0");
}

async fn run_sim(cfg: &Config) {
    // Verify server is up.
    let h = http_req(&cfg.addr, "GET", "/healthz", None, None)
        .await
        .expect("server /healthz unreachable");
    assert_eq!(h.status, 200, "healthz returned {}", h.status);

    // 1. Pre-login all N students before T=0 (realistic: students log in before open).
    println!("=== Phase 1: Logging in {} students (concurrency={}) ===", cfg.students, cfg.login_concurrency);
    let login_t0 = Instant::now();
    let sem = Arc::new(Semaphore::new(cfg.login_concurrency));
    let cookies = Arc::new(Mutex::new(Vec::<String>::with_capacity(cfg.students)));
    let login_errs = Arc::new(Mutex::new(0usize));
    let mut login_handles = Vec::with_capacity(cfg.students);
    for i in 0..cfg.students {
        let addr = cfg.addr.clone();
        let sem = sem.clone();
        let cookies = cookies.clone();
        let login_errs = login_errs.clone();
        login_handles.push(tokio::spawn(async move {
            let _permit = sem.acquire().await.unwrap();
            let body = format!("username=s{i:05}&password={DEMO_PW}");
            match http_req(&addr, "POST", "/login", None, Some(&body)).await {
                Ok(r) if r.status == 303 && r.set_cookie.is_some() => {
                    cookies.lock().await.push(r.set_cookie.unwrap());
                }
                _ => {
                    *login_errs.lock().await += 1;
                }
            }
        }));
    }
    for h in login_handles {
        h.await.unwrap();
    }
    let login_dur = login_t0.elapsed().as_secs_f64();
    let cookies = Arc::try_unwrap(cookies).unwrap().into_inner();
    let login_err_count = *login_errs.lock().await;
    println!(
        "login done: ok={} err={} elapsed={:.2}s throughput={:.1} logins/s",
        cookies.len(),
        login_err_count,
        login_dur,
        cookies.len() as f64 / login_dur
    );
    assert_eq!(cookies.len(), cfg.students, "not all students logged in");

    // Snapshot server CPU/RSS before the enrollment wave.
    let before_proc = cfg.server_pid.and_then(read_proc_rss_and_cpu);

    // 2. Build random schedule across [0, window_ms].
    let mut rng = rand::thread_rng();
    let mut plan: Vec<(u64, i64, String)> = Vec::with_capacity(cfg.students);
    let section_count = if cfg.hot { 10.min(cfg.sections) } else { cfg.sections };
    for cookie in cookies {
        let delay_ms = rng.gen_range(0..=cfg.window_ms);
        let section_id = rng.gen_range(1..=(section_count as i64));
        plan.push((delay_ms, section_id, cookie));
    }

    println!(
        "=== Phase 2: Firing {} enroll requests over {}ms (mode={}, hot={}) ===",
        plan.len(),
        cfg.window_ms,
        cfg.mode,
        cfg.hot
    );

    let wave_t0 = Instant::now();
    let mut handles = Vec::with_capacity(plan.len());
    for (delay_ms, section_id, cookie) in plan {
        let addr = cfg.addr.clone();
        let mode = cfg.mode.clone();
        handles.push(tokio::spawn(async move {
            tokio::time::sleep_until(tokio::time::Instant::from_std(wave_t0 + Duration::from_millis(delay_ms))).await;
            let body = format!("section_id={section_id}");
            let req_t0 = Instant::now();
            let res = http_req(&addr, "POST", "/enroll", Some(&cookie), Some(&body)).await;
            let mut status_ok = false;
            let mut err_kind: Option<&'static str> = None;
            let mut follow_ms = 0.0;
            match res {
                Ok(r) if r.status == 303 => {
                    if mode == "follow-redirect" {
                        let dest = r.location.as_deref().unwrap_or("/student");
                        let ft0 = Instant::now();
                        match http_req(&addr, "GET", dest, Some(&cookie), None).await {
                            Ok(gr) if gr.status == 200 => {
                                follow_ms = ft0.elapsed().as_secs_f64() * 1000.0;
                                status_ok = true;
                            }
                            Ok(_) => err_kind = Some("bad_follow_status"),
                            Err(_) => err_kind = Some("follow_io_err"),
                        }
                    } else {
                        status_ok = true;
                    }
                }
                Ok(_) => err_kind = Some("bad_status"),
                Err(_) => err_kind = Some("io_err"),
            }
            let total_ms = req_t0.elapsed().as_secs_f64() * 1000.0;
            (total_ms, follow_ms, status_ok, err_kind)
        }));
    }

    let mut lats_ms = Vec::with_capacity(cfg.students);
    let mut follow_lats_ms = Vec::with_capacity(cfg.students);
    let mut ok_count = 0usize;
    let mut errs: HashMap<&'static str, usize> = HashMap::new();
    for h in handles {
        let (total_ms, follow_ms, ok, err_kind) = h.await.unwrap();
        if ok {
            ok_count += 1;
            lats_ms.push(total_ms);
            if cfg.mode == "follow-redirect" {
                follow_lats_ms.push(follow_ms);
            }
        } else {
            *errs.entry(err_kind.unwrap_or("unknown")).or_insert(0) += 1;
        }
    }
    let wave_dur = wave_t0.elapsed().as_secs_f64();

    let after_proc = cfg.server_pid.and_then(read_proc_rss_and_cpu);

    println!(
        "wave done: ok={}/{} errs={:?} elapsed={:.3}s effective_throughput={:.1} req/s",
        ok_count,
        cfg.students,
        errs,
        wave_dur,
        ok_count as f64 / wave_dur
    );
    print_latency("enroll_total", &mut lats_ms);
    if !follow_lats_ms.is_empty() {
        print_latency("redirect_get", &mut follow_lats_ms);
    }

    if let (Some((_r0, _h0, c0)), Some((r1, h1, c1))) = (before_proc, after_proc) {
        println!(
            "server resources: cpu_used={:.2}s ({:.1}% of 1 core, {:.1}% of 8 cores) rss={:.1}MB peak_rss={:.1}MB",
            c1 - c0,
            (c1 - c0) / wave_dur * 100.0,
            (c1 - c0) / wave_dur / 8.0 * 100.0,
            r1 as f64 / 1024.0,
            h1 as f64 / 1024.0,
        );
    }

    // 3. Check DB outcomes and invariant directly.
    let conn = rusqlite::Connection::open(&cfg.db_path).expect("open db for audit");
    let bad = db::check_invariant(&conn).expect("check invariant");
    assert!(bad.is_empty(), "SEAT INVARIANT VIOLATED: {bad:?}");

    let oversold: i64 = conn
        .query_row("SELECT COUNT(*) FROM sections WHERE taken > capacity", [], |r| r.get(0))
        .unwrap();
    assert_eq!(oversold, 0, "OVERSOLD SECTIONS FOUND!");

    let total_enrollments: i64 = conn
        .query_row("SELECT COUNT(*) FROM enrollments", [], |r| r.get(0))
        .unwrap();
    let total_taken: i64 = conn
        .query_row("SELECT SUM(taken) FROM sections", [], |r| r.get(0))
        .unwrap();
    assert_eq!(total_enrollments, total_taken);

    let mut stmt = conn
        .prepare("SELECT outcome, COUNT(*) FROM decisions GROUP BY outcome ORDER BY COUNT(*) DESC")
        .unwrap();
    let outcomes: Vec<(String, i64)> = stmt
        .query_map([], |r| Ok((r.get(0)?, r.get(1)?)))
        .unwrap()
        .collect::<Result<Vec<_>, _>>()
        .unwrap();
    println!("decisions: {:?}", outcomes);
    println!("db audit: total_enrollments={total_enrollments} total_taken={total_taken} oversold=0 invariant_violations=0");

    // 4. Double-check /healthz too.
    let h2 = http_req(&cfg.addr, "GET", "/healthz", None, None).await.unwrap();
    assert_eq!(h2.status, 200);
    println!("healthz: {}", h2.body);
}

#[tokio::main]
async fn main() {
    let cfg = parse_args();
    match cfg.subcmd.as_str() {
        "seed" => seed_db(&cfg).expect("seed failed"),
        "run" => run_sim(&cfg).await,
        "max" => run_max(&cfg).await,
        _ => {
            eprintln!("usage: sim10k seed|run|max [flags]");
            std::process::exit(2);
        }
    }
}
