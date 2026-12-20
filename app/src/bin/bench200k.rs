//! 200k-student multi-core HTTP scaling benchmark for the parallel sharded engine.
//!
//! Runs the real Axum HTTP server (`POST /engine/enroll`) on `ext4` with
//! pre-authenticated session cookies (bypassing Argon2id login setup time) so
//! we measure pure multi-core HTTP + sharded engine + adaptive batch WAL scaling.
//!
//! Usage:
//!   taskset -c 0   bench200k --db .b200k.db --wal .b200k.wal --cores 1 --students 200000
//!   taskset -c 0-7 bench200k --db .b200k.db --wal .b200k.wal --cores 8 --students 200000

use std::sync::Arc;
use std::time::{Duration, Instant};

use course_select::engine::Engine;
use course_select::{auth, db, routes, session, temporal};
use rusqlite::params;
use tokio::io::{AsyncReadExt, AsyncWriteExt};
use tokio::net::{TcpListener, TcpStream};

struct ProcIo {
    wchar: u64,
    syscw: u64,
    write_bytes: u64,
}

fn read_io() -> ProcIo {
    let text = std::fs::read_to_string("/proc/self/io").unwrap_or_default();
    let mut io = ProcIo { wchar: 0, syscw: 0, write_bytes: 0 };
    for line in text.lines() {
        let mut it = line.split_whitespace();
        let Some(k) = it.next() else { continue };
        let Some(v) = it.next().and_then(|s| s.parse().ok()) else { continue };
        match k {
            "wchar:" => io.wchar = v,
            "syscw:" => io.syscw = v,
            "write_bytes:" => io.write_bytes = v,
            _ => {}
        }
    }
    io
}

fn read_rss_mb() -> (f64, f64) {
    let text = std::fs::read_to_string("/proc/self/status").unwrap_or_default();
    let mut rss = 0u64;
    let mut hwm = 0u64;
    for line in text.lines() {
        if let Some(r) = line.strip_prefix("VmRSS:") {
            rss = r.split_whitespace().next().and_then(|s| s.parse().ok()).unwrap_or(0);
        } else if let Some(r) = line.strip_prefix("VmHWM:") {
            hwm = r.split_whitespace().next().and_then(|s| s.parse().ok()).unwrap_or(0);
        }
    }
    (rss as f64 / 1024.0, hwm as f64 / 1024.0)
}

fn read_cpu_s() -> f64 {
    let stat = std::fs::read_to_string("/proc/self/stat").unwrap_or_default();
    let Some(rparen) = stat.rfind(')') else { return 0.0 };
    let fields: Vec<&str> = stat[rparen + 2..].split_whitespace().collect();
    let utime: u64 = fields.get(11).and_then(|s| s.parse().ok()).unwrap_or(0);
    let stime: u64 = fields.get(12).and_then(|s| s.parse().ok()).unwrap_or(0);
    (utime + stime) as f64 / 100.0
}

fn seed_db(path: &str, students: usize, sections: usize, cap: i64) {
    let _ = std::fs::remove_file(path);
    let _ = std::fs::remove_file(format!("{path}-wal"));
    let _ = std::fs::remove_file(format!("{path}-shm"));

    let t0 = Instant::now();
    let database = db::open(path).expect("open db");
    let mut conn = database.lock().unwrap();
    let pw = auth::hash("student123");
    let tx = conn.transaction().unwrap();
    tx.execute("INSERT INTO tags (name) VALUES ('SIM-200K')", []).unwrap();
    let tag_id = tx.last_insert_rowid();
    tx.execute("INSERT INTO teachers (name) VALUES ('Dr. Scale')", []).unwrap();
    let tid = tx.last_insert_rowid();

    for s in 0..sections {
        tx.execute(
            "INSERT INTO courses (code, title, credits) VALUES (?1, ?2, 3)",
            params![format!("SC{s:04}"), format!("Scale Course {s}")],
        ).unwrap();
        let cid = tx.last_insert_rowid();
        let mask = temporal::week_mask(1, 16, true, true) as i64;
        tx.execute(
            "INSERT INTO sections (course_id, teacher_id, capacity, location, day, period_lo, period_hi, week_lo, week_hi, week_mask)
             VALUES (?1, ?2, ?3, 'Hall', ?4, ?5, ?5, 1, 16, ?6)",
            params![cid, tid, cap, (s % 7) as i64, ((s / 7) % 10 + 1) as i64, mask],
        ).unwrap();
        let sec_id = tx.last_insert_rowid();
        tx.execute(
            "INSERT INTO tag_plan (tag_id, section_id, kind, quota, min_gpa) VALUES (?1, ?2, 'elective', 5, 0.0)",
            params![tag_id, sec_id],
        ).unwrap();
    }

    {
        let mut iu = tx.prepare("INSERT INTO users (username, pw_hash, role, display_name) VALUES (?1, ?2, 'student', ?3)").unwrap();
        let mut is = tx.prepare("INSERT INTO students (user_id, student_no, gpa) VALUES (?1, ?2, 4.0)").unwrap();
        let mut it = tx.prepare("INSERT INTO student_tags (student_id, tag_id) VALUES (?1, ?2)").unwrap();
        for i in 0..students {
            iu.execute(params![format!("s{i:06}"), pw, format!("S{i}")]).unwrap();
            let uid = tx.last_insert_rowid();
            is.execute(params![uid, format!("N{i:06}")]).unwrap();
            let sid = tx.last_insert_rowid();
            it.execute(params![sid, tag_id]).unwrap();
        }
    }
    tx.commit().unwrap();
    println!("seeded {students} students, {sections} sections (cap={cap}) in {:.2}s", t0.elapsed().as_secs_f64());
}

async fn run_mode(db_path: &str, wal_path: &str, students: usize, sections: usize, cores: usize, workers: usize, http_mode: bool) {
    let _ = std::fs::remove_file(wal_path);
    let database = db::open(db_path).expect("open db");
    let readers = db::ReadPool::open(db_path, cores.max(2), database.clone()).expect("read pool");
    let t_load = Instant::now();
    let engine = {
        let conn = database.lock().unwrap();
        Arc::new(Engine::from_sqlite(&conn, wal_path).expect("load engine"))
    };
    println!(
        "engine loaded {students} students in {:.2}s (rss={:.1}MB)",
        t_load.elapsed().as_secs_f64(),
        read_rss_mb().0
    );

    if !http_mode {
        // Pure multi-core engine throughput (no HTTP/TCP client sharing the same cores).
        let barrier = Arc::new(std::sync::Barrier::new(cores));
        let chunk = (students + cores - 1) / cores;
        let io0 = read_io();
        let cpu0 = read_cpu_s();
        let t0 = Instant::now();
        let mut handles = Vec::new();
        for c in 0..cores {
            let eng = engine.clone();
            let b = barrier.clone();
            let lo = c * chunk + 1;
            let hi = ((c + 1) * chunk).min(students);
            handles.push(std::thread::spawn(move || {
                b.wait();
                let mut ok = 0u64;
                for sid in lo..=hi {
                    let sec_id = ((sid % sections) + 1) as i64;
                    if eng.try_enroll(sid as i64, sec_id) == course_select::engine::FastOutcome::Granted {
                        ok += 1;
                    }
                }
                ok
            }));
        }
        let mut granted = 0u64;
        for h in handles {
            granted += h.join().unwrap();
        }
        let dur = t0.elapsed().as_secs_f64();
        let cpu = read_cpu_s() - cpu0;
        let io1 = read_io();
        // Wait for adaptive idle flush (5ms idle + margin).
        std::thread::sleep(Duration::from_millis(80));
        let st = engine.stats();
        let (rss, hwm) = read_rss_mb();
        println!(
            "ENGINE cores={cores} granted={granted}/{students} elapsed={dur:.4}s throughput={:.0} req/s cpu={cpu:.2}s ({:.1}% of {cores}c) rss={rss:.1}MB hwm={hwm:.1}MB",
            granted as f64 / dur,
            cpu / dur / cores as f64 * 100.0,
        );
        println!(
            "  WAL: flushed_events={} batches={} bytes={:.2}MB write_syscalls={} proc_syscw={} phys_write={:.2}MB invariant_ok={}",
            st.wal_flushed_events,
            st.wal_flushed_batches,
            st.wal_flushed_bytes as f64 / 1024.0 / 1024.0,
            st.wal_write_syscalls,
            io1.syscw.saturating_sub(io0.syscw),
            io1.write_bytes.saturating_sub(io0.write_bytes) as f64 / 1024.0 / 1024.0,
            st.invariant_ok
        );
        assert_eq!(st.total_taken, granted);
        assert!(st.invariant_ok);
        return;
    }

    // Real HTTP loopback mode with keep-alive sessions.
    let sessions = session::Sessions::new();
    let mut cookies = Vec::with_capacity(students);
    for i in 1..=students {
        let tok = sessions.create(session::Session {
            user_id: i as i64,
            username: format!("s{i:06}"),
            display_name: format!("S{i}"),
            role: "student".into(),
            student_id: Some(i as i64),
        });
        cookies.push((format!("sid={tok}"), ((i % sections) + 1) as i64));
    }

    let state = Arc::new(routes::AppState {
        db: database,
        readers,
        engine: engine.clone(),
        sessions,
        auth_permits: Arc::new(tokio::sync::Semaphore::new(cores.max(1))),
    });
    let app = routes::router(state);
    let listener = TcpListener::bind("127.0.0.1:0").await.unwrap();
    let addr = listener.local_addr().unwrap().to_string();
    tokio::spawn(async move {
        let _ = axum::serve(listener, app).await;
    });

    let chunk = (cookies.len() + workers - 1) / workers;
    let mut it = cookies.into_iter();
    let io0 = read_io();
    let cpu0 = read_cpu_s();
    let t0 = Instant::now();
    let mut handles = Vec::new();
    for _ in 0..workers {
        let slice: Vec<(String, i64)> = it.by_ref().take(chunk).collect();
        if slice.is_empty() { continue; }
        let addr = addr.clone();
        handles.push(tokio::spawn(async move {
            let mut stream = TcpStream::connect(&addr).await.unwrap();
            let _ = stream.set_nodelay(true);
            let mut buf = [0u8; 2048];
            let mut ok = 0u64;
            for (cookie, sec_id) in slice {
                let body = format!("section_id={sec_id}");
                let req = format!(
                    "POST /engine/enroll HTTP/1.1\r\nHost: {addr}\r\nCookie: {cookie}\r\nContent-Type: application/x-www-form-urlencoded\r\nContent-Length: {}\r\nConnection: keep-alive\r\n\r\n{body}",
                    body.len()
                );
                stream.write_all(req.as_bytes()).await.unwrap();
                let n = stream.read(&mut buf).await.unwrap();
                if n > 0 && buf[..n].starts_with(b"HTTP/1.1 200") {
                    ok += 1;
                }
            }
            ok
        }));
    }
    let mut granted = 0u64;
    for h in handles {
        granted += h.await.unwrap();
    }
    let dur = t0.elapsed().as_secs_f64();
    let cpu = read_cpu_s() - cpu0;
    tokio::time::sleep(Duration::from_millis(80)).await;
    let io1 = read_io();
    let st = engine.stats();
    let (rss, hwm) = read_rss_mb();
    println!(
        "HTTP cores={cores} workers={workers} granted={granted}/{students} elapsed={dur:.3}s throughput={:.0} req/s cpu={cpu:.2}s ({:.1}% of {cores}c) rss={rss:.1}MB hwm={hwm:.1}MB",
        granted as f64 / dur,
        cpu / dur / cores as f64 * 100.0,
    );
    println!(
        "  WAL: flushed_events={} batches={} bytes={:.2}MB write_syscalls={} proc_syscw={} phys_write={:.2}MB invariant_ok={}",
        st.wal_flushed_events,
        st.wal_flushed_batches,
        st.wal_flushed_bytes as f64 / 1024.0 / 1024.0,
        st.wal_write_syscalls,
        io1.syscw.saturating_sub(io0.syscw),
        io1.write_bytes.saturating_sub(io0.write_bytes) as f64 / 1024.0 / 1024.0,
        st.invariant_ok
    );
    assert_eq!(st.total_taken, granted);
    assert!(st.invariant_ok);
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let sub = args.get(1).map(|s| s.as_str()).unwrap_or("help");
    let mut db_path = ".b200k.db".to_string();
    let mut wal_path = ".b200k.wal".to_string();
    let mut students = 200_000usize;
    let mut sections = 500usize;
    let mut cap = 500i64;
    let mut cores = 1usize;
    let mut workers = 64usize;
    let mut i = 2;
    while i < args.len() {
        match args[i].as_str() {
            "--db" => { i += 1; db_path = args[i].clone(); }
            "--wal" => { i += 1; wal_path = args[i].clone(); }
            "--students" => { i += 1; students = args[i].parse().unwrap(); }
            "--sections" => { i += 1; sections = args[i].parse().unwrap(); }
            "--cap" => { i += 1; cap = args[i].parse().unwrap(); }
            "--cores" => { i += 1; cores = args[i].parse().unwrap(); }
            "--workers" => { i += 1; workers = args[i].parse().unwrap(); }
            other => { eprintln!("unknown flag: {other}"); std::process::exit(2); }
        }
        i += 1;
    }

    match sub {
        "seed" => seed_db(&db_path, students, sections, cap),
        "engine" => {
            let rt = tokio::runtime::Builder::new_multi_thread().worker_threads(cores).enable_all().build().unwrap();
            rt.block_on(run_mode(&db_path, &wal_path, students, sections, cores, workers, false));
        }
        "http" => {
            let rt = tokio::runtime::Builder::new_multi_thread().worker_threads(cores).enable_all().build().unwrap();
            rt.block_on(run_mode(&db_path, &wal_path, students, sections, cores, workers, true));
        }
        _ => { eprintln!("usage: bench200k seed|engine|http [flags]"); std::process::exit(2); }
    }
}
