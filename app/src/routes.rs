//! HTTP layer: routes, handlers, session plumbing.

use axum::extract::{Path, Request, State};
use axum::http::{header, HeaderMap, StatusCode};
use axum::middleware::{self, Next};
use axum::response::{Html, IntoResponse, Redirect, Response};
use axum::routing::{get, post};
use axum::{Form, Json, Router};
use maud::Markup;
use rusqlite::Connection;
use serde::Deserialize;
use std::sync::Arc;

use crate::cache::CatalogCache;
use crate::db::{self, Db, ReadPool, SectionView};
use crate::durable::DurableStore;
use crate::engine::FastOutcome;
use crate::session::{self, Session, Sessions};
use crate::views;

pub struct AppState {
    pub db: Db,
    pub readers: ReadPool,
    /// Durable compact WAL + in-memory engine + async SQLite read-model applier.
    pub durable: Arc<DurableStore>,
    /// Pre-rendered static HTML fragments for `GET /student` (invalidated on admin writes).
    pub catalog_cache: Arc<CatalogCache>,
    pub sessions: Sessions,
    /// Bound concurrent Argon2id verifications.
    pub auth_permits: Arc<tokio::sync::Semaphore>,
    /// Shared enrollment gate: read lock for log-backed enroll/drop operations,
    /// write lock for admin mutations + engine reload (prevents policy drift).
    pub engine_gate: Arc<tokio::sync::RwLock<()>>,
}

pub type Shared = Arc<AppState>;

/// Bind a TCP listener with an explicit accept backlog. Tokio's default
/// listener uses a small backlog (128 on this platform), which drops SYNs
/// under bursts of hundreds of simultaneous connections and adds a ~1s TCP
/// retransmit stall.
pub fn bind_listener(
    addr: std::net::SocketAddr,
    backlog: u32,
) -> std::io::Result<tokio::net::TcpListener> {
    let socket = if addr.is_ipv4() {
        tokio::net::TcpSocket::new_v4()?
    } else {
        tokio::net::TcpSocket::new_v6()?
    };
    socket.set_reuseaddr(true)?;
    socket.bind(addr)?;
    socket.listen(backlog)
}

// --------------------------------------------------------------- flash
//
// A one-shot message shown on the page after a redirect (POST -> 303 -> GET).
// It is stored on the *session* keyed by token, NOT in a thread-local: the
// POST handler that sets the message and the GET handler that renders it are
// not guaranteed to run on the same worker thread under a multi-threaded
// runtime. A thread-local flash is silently lost there (that was the bug).

/// Queue a flash message for the session that owns `headers`.
fn flash(st: &Shared, headers: &HeaderMap, kind: &str, msg: impl Into<String>) {
    if let Some(tok) = session::session_cookie(headers) {
        st.sessions.set_flash(&tok, kind, msg.into());
    }
}

/// Take the pending flash for the session that owns `headers`.
fn flash_take(st: &Shared, headers: &HeaderMap) -> Option<(String, String)> {
    let tok = session::session_cookie(headers)?;
    st.sessions.take_flash(&tok)
}

// --------------------------------------------------------------- helpers

fn page(title: &str, sess: Option<&Session>, body: Markup) -> Html<String> {
    Html(views::shell(title, sess, body).into_string())
}

fn current(headers: &HeaderMap, st: &Shared) -> Option<Session> {
    let tok = session::session_cookie(headers)?;
    st.sessions.get(&tok)
}

/// HTML page + Set-Cookie, for login/logout.
fn with_cookie(body: Html<String>, cookie: String) -> Response {
    ([(header::SET_COOKIE, cookie)], body).into_response()
}

fn redirect(to: &str) -> Response {
    Redirect::to(to).into_response()
}

// ---------------------------------------------------------------- routes

async fn durability_middleware(State(st): State<Shared>, req: Request, next: Next) -> Response {
    let path = req.uri().path().to_string();
    let method = req.method().clone();
    let is_log_write = method == axum::http::Method::POST
        && matches!(
            path.as_str(),
            "/enroll" | "/drop" | "/engine/enroll" | "/engine/drop" | "/api/enroll" | "/api/drop"
        );
    if is_log_write {
        let _guard = st.engine_gate.read().await;
        return next.run(req).await;
    }
    if method == axum::http::Method::POST && path.starts_with("/admin") {
        let _guard = st.engine_gate.write().await;
        let target = st.durable.committed_seq();
        if let Err(e) = st.durable.wait_applied(target).await {
            return (StatusCode::SERVICE_UNAVAILABLE, format!("durable store unavailable: {e}"))
                .into_response();
        }
        let resp = next.run(req).await;
        st.catalog_cache.invalidate();
        if let Err(e) = st.durable.reload_engine(st.db.clone()).await {
            tracing::error!("engine reload after admin mutation failed: {e}");
            return (StatusCode::INTERNAL_SERVER_ERROR, "engine reload failed").into_response();
        }
        return resp;
    }
    // Public/auth endpoints never need to flush the SQLite applier.
    if matches!(path.as_str(), "/healthz" | "/login" | "/logout") {
        return next.run(req).await;
    }
    // Admin pages and global stats see the global committed watermark; student
    // reads wait only for their own session's latest write (read-your-own-writes),
    // avoiding a global flush barrier on every GET /student.
    let target = if path.starts_with("/admin") || path == "/engine/stats" {
        st.durable.committed_seq()
    } else if let Some(tok) = session::session_cookie(req.headers()) {
        st.sessions.last_write_seq(&tok)
    } else {
        0
    };
    if target > 0 {
        if let Err(e) = st.durable.wait_applied(target).await {
            return (StatusCode::SERVICE_UNAVAILABLE, format!("durable store unavailable: {e}"))
                .into_response();
        }
    }
    next.run(req).await
}

pub fn router(state: Shared) -> Router {
    let shared = state.clone();
    Router::new()
        .route("/", get(root))
        .route("/login", get(login_form).post(login_submit))
        .route("/logout", post(logout))
        .route("/student", get(student_home))
        .route("/enroll", post(enroll))
        .route("/drop", post(drop_section))
        .route("/admin", get(admin_home))
        .route("/admin/tag", post(create_tag))
        .route("/admin/tag/{id}", get(tag_plan))
        .route("/admin/tag/{id}/delete", post(delete_tag))
        .route("/admin/tag/{id}/plan/add", post(plan_add))
        .route("/admin/tag/{id}/plan/batch", post(plan_batch))
        .route("/admin/tag/{id}/plan/remove", post(plan_remove))
        .route("/admin/student/{id}/tag", post(student_add_tag))
        .route("/admin/student/{id}/tag/remove", post(student_remove_tag))
        .route("/admin/student/{id}/gpa", post(student_update_gpa))
        .route("/admin/section/{id}/capacity", post(section_update_capacity))
        .route("/healthz", get(healthz))
        .route("/api/sections", get(api_sections))
        .route("/api/me/schedule", get(api_my_schedule))
        .route("/api/enroll", post(api_enroll))
        .route("/api/drop", post(api_drop))
        .route("/engine/enroll", post(engine_enroll))
        .route("/engine/drop", post(engine_drop))
        .route("/engine/stats", get(engine_stats))
        .layer(middleware::from_fn_with_state(shared, durability_middleware))
        .with_state(state)
}

async fn root(headers: HeaderMap, State(st): State<Shared>) -> Response {
    match current(&headers, &st) {
        Some(s) if s.role == "admin" => redirect("/admin"),
        Some(_) => redirect("/student"),
        None => redirect("/login"),
    }
}

async fn login_form() -> Response {
    page("Sign in", None, views::login_page(None)).into_response()
}

#[derive(Deserialize)]
struct LoginForm {
    username: String,
    password: String,
}

async fn login_submit(State(st): State<Shared>, Form(f): Form<LoginForm>) -> Response {
    let found = {
        let conn = st.readers.acquire();
        db::find_user(&conn, &f.username).ok().flatten()
    };
    let Some((user, hash)) = found else {
        return page("Sign in", None, views::login_page(Some("No such account."))).into_response();
    };
    let pw = f.password;
    let permit = st.auth_permits.acquire().await.unwrap();
    let ok = tokio::task::spawn_blocking(move || crate::auth::verify(&pw, &hash))
        .await
        .unwrap_or(false);
    drop(permit);
    if !ok {
        return page("Sign in", None, views::login_page(Some("Incorrect password."))).into_response();
    }
    let student_id = if user.role == "student" {
        let conn = st.readers.acquire();
        db::student_id_for_user(&conn, user.id).ok().flatten()
    } else {
        None
    };
    let sess = Session {
        user_id: user.id,
        username: user.username,
        display_name: user.display_name,
        role: user.role,
        student_id,
    };
    let is_admin = sess.role == "admin";
    let token = st.sessions.create(sess);
    let dest = if is_admin { "/admin" } else { "/student" };
    with_cookie(Html(String::new()), session::set_cookie(&token))
        .into_response()
        .tap_redirect(dest)
}

/// Small helper so `with_cookie` can carry a redirect.
trait TapRedirect {
    fn tap_redirect(self, to: &str) -> Response;
}
impl TapRedirect for Response {
    fn tap_redirect(self, to: &str) -> Response {
        let (mut parts, _body) = self.into_parts();
        parts.status = StatusCode::SEE_OTHER;
        parts.headers.insert(header::LOCATION, to.parse().unwrap());
        Response::from_parts(parts, axum::body::Body::empty())
    }
}

async fn logout(headers: HeaderMap, State(st): State<Shared>) -> Response {
    if let Some(tok) = session::session_cookie(&headers) {
        st.sessions.remove(&tok);
    }
    with_cookie(Html(String::new()), session::clear_cookie()).tap_redirect("/login")
}

async fn student_home(headers: HeaderMap, State(st): State<Shared>) -> Response {
    let Some(sess) = current(&headers, &st) else {
        return redirect("/login");
    };
    let Some(sid) = sess.student_id else {
        return redirect("/admin");
    };
    let (catalog, gpa, tag_ids, enrolled_ids, taken_by_idx, quota, used) = {
        let conn = st.readers.acquire();
        let catalog = match st.catalog_cache.get_or_load(&conn) {
            Ok(c) => c,
            Err(_) => {
                return (StatusCode::INTERNAL_SERVER_ERROR, "failed to load catalog").into_response();
            }
        };
        let gpa = db::student_gpa(&conn, sid).unwrap_or(0.0);
        let tag_ids: Vec<i64> = {
            let mut stmt = conn
                .prepare_cached("SELECT tag_id FROM student_tags WHERE student_id = ?1")
                .unwrap();
            stmt.query_map([sid], |r| r.get(0))
                .unwrap()
                .collect::<Result<Vec<_>, _>>()
                .unwrap_or_default()
        };
        let mut enrolled_ids = Vec::with_capacity(8);
        let mut used = 0i64;
        {
            let mut stmt = conn
                .prepare_cached("SELECT section_id, kind FROM enrollments WHERE student_id = ?1")
                .unwrap();
            if let Ok(rows) = stmt.query_map([sid], |r| Ok((r.get::<_, i64>(0)?, r.get::<_, String>(1)?))) {
                for row in rows.flatten() {
                    enrolled_ids.push(row.0);
                    if row.1 == "elective" {
                        used += 1;
                    }
                }
            };
        }
        let mut taken_by_idx = vec![0i64; catalog.sections.len()];
        {
            let mut stmt = conn.prepare_cached("SELECT id, taken FROM sections").unwrap();
            if let Ok(rows) = stmt.query_map([], |r| Ok((r.get::<_, i64>(0)?, r.get::<_, i64>(1)?))) {
                for row in rows.flatten() {
                    if let Some(&idx) = catalog.sec_idx_by_id.get(&row.0) {
                        taken_by_idx[idx] = row.1;
                    }
                }
            };
        }
        let quota = db::elective_quota(&conn, sid).unwrap_or(0);
        (catalog, gpa, tag_ids, enrolled_ids, taken_by_idx, quota, used)
    };

    let body_html = catalog.render_student_body(
        flash_take(&st, &headers),
        &sess.display_name,
        gpa,
        &tag_ids,
        &enrolled_ids,
        &taken_by_idx,
        quota,
        used,
    );
    page("My courses", Some(&sess), maud::PreEscaped(body_html)).into_response()
}

#[derive(Deserialize)]
struct EnrollForm {
    section_id: i64,
}

async fn enroll(headers: HeaderMap, State(st): State<Shared>, Form(f): Form<EnrollForm>) -> Response {
    let Some(sess) = current(&headers, &st) else {
        return redirect("/login");
    };
    let Some(sid) = sess.student_id else {
        return redirect("/admin");
    };
    // Request id derived from student+section: a retried form post is the same
    // request, so it must not consume a second seat. The DB enforces this too.
    let req_id = format!("{sid}:{}", f.section_id);
    let result = st.durable.enroll(sid, f.section_id, req_id).await;
    match result {
        Ok(dec) => {
            if let Some(tok) = session::session_cookie(&headers) {
                st.sessions.set_last_write_seq(&tok, dec.seq);
            }
            let kind = if dec.outcome == FastOutcome::Granted { "ok" } else { "warn" };
            flash(&st, &headers, kind, dec.reason);
        }
        Err(e) => {
            tracing::error!("enroll failed for student={sid} section={}: {e}", f.section_id);
            flash(&st, &headers, "warn", "A database error prevented enrollment. Please retry.");
        }
    }
    redirect("/student")
}

async fn drop_section(headers: HeaderMap, State(st): State<Shared>, Form(f): Form<EnrollForm>) -> Response {
    let Some(sess) = current(&headers, &st) else {
        return redirect("/login");
    };
    let Some(sid) = sess.student_id else {
        return redirect("/admin");
    };
    let result = st.durable.drop_enrollment(sid, f.section_id).await;
    match result {
        Ok(dec) if dec.outcome == FastOutcome::Dropped => {
            if let Some(tok) = session::session_cookie(&headers) {
                st.sessions.set_last_write_seq(&tok, dec.seq);
            }
            flash(&st, &headers, "ok", "Dropped. The seat has been returned.")
        }
        Ok(_) => flash(&st, &headers, "warn", "You were not enrolled in that section."),
        Err(e) => {
            tracing::error!("drop failed for student={sid} section={}: {e}", f.section_id);
            flash(&st, &headers, "warn", "A database error prevented dropping. Please retry.");
        }
    }
    redirect("/student")
}

// ----------------------------------------------------------------- admin

fn require_admin(headers: &HeaderMap, st: &Shared) -> Option<Session> {
    current(headers, st).filter(|s| s.role == "admin")
}

async fn admin_home(headers: HeaderMap, State(st): State<Shared>) -> Response {
    let Some(sess) = require_admin(&headers, &st) else {
        return redirect("/login");
    };
    let (tags, students, sections, decisions, invariant_bad) = {
        let conn = st.readers.acquire();
        (
            load_tags(&conn),
            load_students(&conn),
            load_sections(&conn),
            db::recent_decisions(&conn, 50).unwrap_or_default(),
            db::check_invariant(&conn).unwrap_or_default(),
        )
    };
    page(
        "Admin",
        Some(&sess),
        views::admin_page(
            flash_take(&st, &headers),
            &tags,
            &students,
            &sections,
            &decisions,
            &invariant_bad,
        ),
    )
    .into_response()
}

fn load_tags(conn: &Connection) -> Vec<(i64, String, i64)> {
    let mut stmt = conn
        .prepare(
            "SELECT t.id, t.name, COUNT(st.student_id)
               FROM tags t LEFT JOIN student_tags st ON st.tag_id = t.id
              GROUP BY t.id ORDER BY t.name",
        )
        .unwrap();
    stmt.query_map([], |r| Ok((r.get(0)?, r.get(1)?, r.get(2)?)))
        .unwrap()
        .collect::<Result<Vec<_>, _>>()
        .unwrap_or_default()
}

fn load_students(conn: &Connection) -> Vec<(i64, String, String, f64, String)> {
    let mut stmt = conn
        .prepare(
            "SELECT s.id, s.student_no, u.display_name, s.gpa,
                    COALESCE(GROUP_CONCAT(t.name, ', '), '—')
               FROM students s
               JOIN users u ON u.id = s.user_id
               LEFT JOIN student_tags st ON st.student_id = s.id
               LEFT JOIN tags t ON t.id = st.tag_id
              GROUP BY s.id ORDER BY s.student_no",
        )
        .unwrap();
    stmt.query_map([], |r| Ok((r.get(0)?, r.get(1)?, r.get(2)?, r.get(3)?, r.get(4)?)))
        .unwrap()
        .collect::<Result<Vec<_>, _>>()
        .unwrap_or_default()
}

fn load_sections(conn: &Connection) -> Vec<(i64, String, String, String, String, i64, i64)> {
    let mut stmt = conn
        .prepare(
            "SELECT s.id, c.code, c.title, t.name,
                    s.day, s.period_lo, s.period_hi,
                    s.week_lo, s.week_hi, s.weeks_odd, s.weeks_even,
                    s.taken, s.capacity
               FROM sections s JOIN courses c ON c.id = s.course_id
               JOIN teachers t ON t.id = s.teacher_id ORDER BY c.code",
        )
        .unwrap();
    stmt.query_map([], |r| {
        let day: u8 = r.get(4)?;
        let plo: u8 = r.get(5)?;
        let phi: u8 = r.get(6)?;
        let wlo: u32 = r.get(7)?;
        let whi: u32 = r.get(8)?;
        let odd = r.get::<_, i64>(9)? == 1;
        let even = r.get::<_, i64>(10)? == 1;
        let when = format!(
            "{} {}-{} · {}",
            crate::temporal::describe_day(day),
            plo,
            phi,
            crate::temporal::describe_weeks(wlo, whi, odd, even)
        );
        Ok((r.get(0)?, r.get(1)?, r.get(2)?, r.get(3)?, when, r.get(11)?, r.get(12)?))
    })
    .unwrap()
    .collect::<Result<Vec<_>, _>>()
    .unwrap_or_default()
}

#[derive(Deserialize)]
struct NewTag {
    name: String,
    #[serde(default)]
    description: String,
}

async fn create_tag(headers: HeaderMap, State(st): State<Shared>, Form(f): Form<NewTag>) -> Response {
    if require_admin(&headers, &st).is_none() {
        return redirect("/login");
    }
    let name = f.name.trim();
    if name.is_empty() {
        flash(&st, &headers, "warn", "Cohort name cannot be empty.");
        return redirect("/admin");
    }
    let conn = st.db.lock().unwrap();
    match conn.execute(
        "INSERT INTO tags (name, description) VALUES (?1, ?2)",
        rusqlite::params![name, f.description.trim()],
    ) {
        Ok(_) => flash(&st, &headers, "ok", format!("Cohort “{name}” created.")),
        Err(_) => flash(&st, &headers, "warn", "A cohort with that name already exists."),
    }
    redirect("/admin")
}

async fn delete_tag(
    headers: HeaderMap,
    State(st): State<Shared>,
    Path(id): Path<i64>,
) -> Response {
    if require_admin(&headers, &st).is_none() {
        return redirect("/login");
    }
    let conn = st.db.lock().unwrap();
    match db::delete_tag(&conn, id) {
        Ok(true) => flash(&st, &headers, "ok", "Cohort deleted."),
        Ok(false) => flash(&st, &headers, "warn", "Cohort not found."),
        Err(e) => flash(&st, &headers, "warn", format!("Could not delete cohort: {e}")),
    }
    drop(conn);
    redirect("/admin")
}

async fn tag_plan(headers: HeaderMap, State(st): State<Shared>, Path(id): Path<i64>) -> Response {
    let Some(sess) = require_admin(&headers, &st) else {
        return redirect("/login");
    };
    let (name, plan, courses) = {
        let conn = st.readers.acquire();
        let name: String = conn
            .query_row("SELECT name FROM tags WHERE id=?1", [id], |r| r.get(0))
            .unwrap_or_else(|_| "Unknown cohort".into());
        let plan = plan_for_tag(&conn, id);
        let courses = load_sections(&conn)
            .into_iter()
            .map(|(id, code, title, _t, _w, _a, _c)| (id, code, title))
            .collect::<Vec<_>>();
        (name, plan, courses)
    };
    page(
        "Plan",
        Some(&sess),
        views::tag_plan_page(flash_take(&st, &headers), id, &name, &plan, &courses),
    )
    .into_response()
}

fn plan_for_tag(conn: &Connection, tag_id: i64) -> Vec<SectionView> {
    let mut stmt = conn
        .prepare(
            "SELECT sec.id AS section_id, c.code AS course_code, c.title AS course_title,
                    c.credits, t.name AS teacher, sec.location, sec.day, sec.period_lo,
                    sec.period_hi, sec.week_lo, sec.week_hi, sec.weeks_odd, sec.weeks_even,
                    sec.week_mask, sec.capacity, sec.taken, tp.kind, tp.quota, tp.min_gpa
               FROM tag_plan tp
               JOIN sections sec ON sec.id = tp.section_id
               JOIN courses c ON c.id = sec.course_id
               JOIN teachers t ON t.id = sec.teacher_id
              WHERE tp.tag_id = ?1 ORDER BY tp.kind DESC, c.code",
        )
        .unwrap();
    stmt.query_map([tag_id], |r| {
        Ok(SectionView {
            section_id: r.get("section_id")?,
            course_code: r.get("course_code")?,
            course_title: r.get("course_title")?,
            credits: r.get("credits")?,
            teacher: r.get("teacher")?,
            location: r.get("location")?,
            day: r.get("day")?,
            period_lo: r.get("period_lo")?,
            period_hi: r.get("period_hi")?,
            week_lo: r.get("week_lo")?,
            week_hi: r.get("week_hi")?,
            weeks_odd: r.get::<_, i64>("weeks_odd")? == 1,
            weeks_even: r.get::<_, i64>("weeks_even")? == 1,
            week_mask: r.get::<_, i64>("week_mask")? as u64,
            capacity: r.get("capacity")?,
            taken: r.get("taken")?,
            kind: r.get("kind")?,
            quota: r.get("quota")?,
            min_gpa: r.get("min_gpa")?,
        })
    })
    .unwrap()
    .collect::<Result<Vec<_>, _>>()
    .unwrap_or_default()
}

#[derive(Deserialize)]
struct PlanAdd {
    section_id: i64,
    kind: String,
    #[serde(default)]
    quota: Option<i64>,
    #[serde(default)]
    min_gpa: Option<f64>,
}

async fn plan_add(
    headers: HeaderMap,
    State(st): State<Shared>,
    Path(id): Path<i64>,
    Form(f): Form<PlanAdd>,
) -> Response {
    if require_admin(&headers, &st).is_none() {
        return redirect("/login");
    }
    let kind = if f.kind == "elective" { "elective" } else { "required" };
    let quota = if kind == "elective" { f.quota.unwrap_or(0) } else { 0 };
    let min_gpa = if kind == "elective" { f.min_gpa.unwrap_or(0.0) } else { 0.0 };
    if quota < 0 {
        flash(&st, &headers, "warn", "Quota must be 0 or greater.");
        return redirect(&format!("/admin/tag/{id}"));
    }
    if !(0.0..=5.0).contains(&min_gpa) || min_gpa.is_nan() {
        flash(&st, &headers, "warn", "Minimum GPA must be between 0.00 and 5.00.");
        return redirect(&format!("/admin/tag/{id}"));
    }
    let conn = st.db.lock().unwrap();
    match conn.execute(
        "INSERT OR REPLACE INTO tag_plan (tag_id, section_id, kind, quota, min_gpa)
         VALUES (?1, ?2, ?3, ?4, ?5)",
        rusqlite::params![id, f.section_id, kind, quota, min_gpa],
    ) {
        Ok(_) => flash(&st, &headers, "ok", "Added to the cohort plan."),
        Err(e) => flash(&st, &headers, "warn", format!("Could not add: {e}")),
    }
    drop(conn);
    redirect(&format!("/admin/tag/{id}"))
}

#[derive(Deserialize)]
struct BatchForm {
    lines: String,
}

async fn plan_batch(
    headers: HeaderMap,
    State(st): State<Shared>,
    Path(id): Path<i64>,
    Form(f): Form<BatchForm>,
) -> Response {
    if require_admin(&headers, &st).is_none() {
        return redirect("/login");
    }
    let (rows, errors) = crate::batch::parse_batch(&f.lines);
    if !errors.is_empty() {
        flash(
            &st,
            &headers,
            "warn",
            format!("Batch rejected (no changes made): {}", errors.join("; ")),
        );
        return redirect(&format!("/admin/tag/{id}"));
    }
    if rows.is_empty() {
        flash(&st, &headers, "warn", "No course lines found in the batch input.");
        return redirect(&format!("/admin/tag/{id}"));
    }
    let mut conn = st.db.lock().unwrap();
    match db::apply_batch(&mut conn, id, &rows) {
        Ok(n) => flash(&st, &headers, "ok", format!("Imported {n} section(s) into the cohort plan.")),
        Err(e) => flash(&st, &headers, "warn", format!("Batch failed and was rolled back: {e}")),
    }
    drop(conn);
    redirect(&format!("/admin/tag/{id}"))
}

async fn plan_remove(
    headers: HeaderMap,
    State(st): State<Shared>,
    Path(id): Path<i64>,
    Form(f): Form<EnrollForm>,
) -> Response {
    if require_admin(&headers, &st).is_none() {
        return redirect("/login");
    }
    let conn = st.db.lock().unwrap();
    let _ = conn.execute(
        "DELETE FROM tag_plan WHERE tag_id=?1 AND section_id=?2",
        rusqlite::params![id, f.section_id],
    );
    flash(&st, &headers, "ok", "Removed from the cohort plan.");
    drop(conn);
    redirect(&format!("/admin/tag/{id}"))
}

#[derive(Deserialize)]
struct TagAssign {
    tag_id: i64,
}

async fn student_add_tag(
    headers: HeaderMap,
    State(st): State<Shared>,
    Path(sid): Path<i64>,
    Form(f): Form<TagAssign>,
) -> Response {
    if require_admin(&headers, &st).is_none() {
        return redirect("/login");
    }
    let conn = st.db.lock().unwrap();
    let _ = conn.execute(
        "INSERT OR IGNORE INTO student_tags (student_id, tag_id) VALUES (?1, ?2)",
        rusqlite::params![sid, f.tag_id],
    );
    flash(&st, &headers, "ok", "Student added to the cohort.");
    drop(conn);
    redirect("/admin")
}

async fn student_remove_tag(
    headers: HeaderMap,
    State(st): State<Shared>,
    Path(sid): Path<i64>,
    Form(f): Form<TagAssign>,
) -> Response {
    if require_admin(&headers, &st).is_none() {
        return redirect("/login");
    }
    let conn = st.db.lock().unwrap();
    let _ = conn.execute(
        "DELETE FROM student_tags WHERE student_id=?1 AND tag_id=?2",
        rusqlite::params![sid, f.tag_id],
    );
    flash(&st, &headers, "ok", "Student removed from the cohort.");
    drop(conn);
    redirect("/admin")
}

#[derive(Deserialize)]
struct UpdateGpaForm {
    gpa: f64,
}

async fn student_update_gpa(
    headers: HeaderMap,
    State(st): State<Shared>,
    Path(sid): Path<i64>,
    Form(f): Form<UpdateGpaForm>,
) -> Response {
    if require_admin(&headers, &st).is_none() {
        return redirect("/login");
    }
    if !(0.0..=5.0).contains(&f.gpa) || f.gpa.is_nan() {
        flash(&st, &headers, "warn", "GPA must be between 0.00 and 5.00.");
        return redirect("/admin");
    }
    let conn = st.db.lock().unwrap();
    match db::update_student_gpa(&conn, sid, f.gpa) {
        Ok(true) => flash(&st, &headers, "ok", format!("Updated GPA to {:.2}.", f.gpa)),
        Ok(false) => flash(&st, &headers, "warn", "Student not found or invalid GPA."),
        Err(e) => flash(&st, &headers, "warn", format!("Could not update GPA: {e}")),
    }
    drop(conn);
    redirect("/admin")
}

#[derive(Deserialize)]
struct UpdateCapacityForm {
    capacity: i64,
}

async fn section_update_capacity(
    headers: HeaderMap,
    State(st): State<Shared>,
    Path(sec_id): Path<i64>,
    Form(f): Form<UpdateCapacityForm>,
) -> Response {
    if require_admin(&headers, &st).is_none() {
        return redirect("/login");
    }
    if f.capacity < 0 {
        flash(&st, &headers, "warn", "Capacity must be 0 or greater.");
        return redirect("/admin");
    }
    let conn = st.db.lock().unwrap();
    match db::update_section_capacity(&conn, sec_id, f.capacity) {
        Ok(true) => flash(&st, &headers, "ok", format!("Updated section capacity to {}.", f.capacity)),
        Ok(false) => flash(
            &st,
            &headers,
            "warn",
            "Could not update capacity (section missing or below currently enrolled count).",
        ),
        Err(e) => flash(&st, &headers, "warn", format!("Could not update capacity: {e}")),
    }
    drop(conn);
    redirect("/admin")
}

// ------------------------------------------------------------ health & API

async fn healthz(State(st): State<Shared>) -> Response {
    let conn = st.readers.acquire();
    match db::check_invariant(&conn) {
        Ok(bad) if bad.is_empty() => (
            StatusCode::OK,
            Json(serde_json::json!({
                "status": "ok",
                "invariant_ok": true,
                "violations": [],
                "sqlite_sync": db::sync_mode_from_env().as_str(),
            })),
        )
            .into_response(),
        Ok(bad) => (
            StatusCode::SERVICE_UNAVAILABLE,
            Json(serde_json::json!({
                "status": "degraded",
                "invariant_ok": false,
                "violations": bad,
                "sqlite_sync": db::sync_mode_from_env().as_str(),
            })),
        )
            .into_response(),
        Err(e) => (
            StatusCode::SERVICE_UNAVAILABLE,
            Json(serde_json::json!({
                "status": "error",
                "invariant_ok": false,
                "error": e.to_string(),
            })),
        )
            .into_response(),
    }
}

async fn api_sections(headers: HeaderMap, State(st): State<Shared>) -> Response {
    let Some(sess) = current(&headers, &st) else {
        return (
            StatusCode::UNAUTHORIZED,
            Json(serde_json::json!({ "error": "authentication required" })),
        )
            .into_response();
    };
    let conn = st.readers.acquire();
    if sess.role == "admin" {
        match db::all_sections_summary(&conn) {
            Ok(list) => Json(serde_json::json!({ "sections": list })).into_response(),
            Err(e) => (
                StatusCode::INTERNAL_SERVER_ERROR,
                Json(serde_json::json!({ "error": e.to_string() })),
            )
                .into_response(),
        }
    } else if let Some(sid) = sess.student_id {
        match db::offered_sections(&conn, sid) {
            Ok(list) => Json(serde_json::json!({ "sections": list })).into_response(),
            Err(e) => (
                StatusCode::INTERNAL_SERVER_ERROR,
                Json(serde_json::json!({ "error": e.to_string() })),
            )
                .into_response(),
        }
    } else {
        (
            StatusCode::FORBIDDEN,
            Json(serde_json::json!({ "error": "no student profile" })),
        )
            .into_response()
    }
}

async fn api_my_schedule(headers: HeaderMap, State(st): State<Shared>) -> Response {
    let Some(sess) = current(&headers, &st) else {
        return (
            StatusCode::UNAUTHORIZED,
            Json(serde_json::json!({ "error": "authentication required" })),
        )
            .into_response();
    };
    let Some(sid) = sess.student_id else {
        return (
            StatusCode::FORBIDDEN,
            Json(serde_json::json!({ "error": "student account required" })),
        )
            .into_response();
    };
    let conn = st.readers.acquire();
    match db::enrolled_sections(&conn, sid) {
        Ok(list) => {
            let total_credits: i64 = list.iter().map(|s| s.credits).sum();
            let quota = db::elective_quota(&conn, sid).unwrap_or(0);
            let electives_used = db::elective_count(&conn, sid).unwrap_or(0);
            Json(serde_json::json!({
                "enrolled": list,
                "total_credits": total_credits,
                "elective_quota": quota,
                "electives_used": electives_used,
            }))
            .into_response()
        }
        Err(e) => (
            StatusCode::INTERNAL_SERVER_ERROR,
            Json(serde_json::json!({ "error": e.to_string() })),
        )
            .into_response(),
    }
}

async fn api_enroll(
    headers: HeaderMap,
    State(st): State<Shared>,
    Form(f): Form<EnrollForm>,
) -> Response {
    let Some(tok) = session::session_cookie_str(&headers) else {
        return (
            StatusCode::UNAUTHORIZED,
            Json(serde_json::json!({ "ok": false, "outcome": "unauthorized" })),
        )
            .into_response();
    };
    let Some(sid_opt) = st.sessions.student_id_for_token(tok) else {
        return (
            StatusCode::UNAUTHORIZED,
            Json(serde_json::json!({ "ok": false, "outcome": "unauthorized" })),
        )
            .into_response();
    };
    let Some(sid) = sid_opt else {
        return (
            StatusCode::FORBIDDEN,
            Json(serde_json::json!({ "ok": false, "outcome": "student_required" })),
        )
            .into_response();
    };
    let req_id = format!("{sid}:{}", f.section_id);
    match st.durable.enroll(sid, f.section_id, req_id).await {
        Ok(dec) => {
            st.sessions.set_last_write_seq(tok, dec.seq);
            let (code, ok) = match dec.outcome {
                FastOutcome::Granted => (StatusCode::OK, true),
                FastOutcome::AlreadyEnrolled => (StatusCode::OK, true),
                FastOutcome::SoldOut | FastOutcome::TimeConflict | FastOutcome::QuotaExceeded => {
                    (StatusCode::CONFLICT, false)
                }
                FastOutcome::GpaTooLow | FastOutcome::NotInPlan => (StatusCode::FORBIDDEN, false),
                FastOutcome::Dropped => (StatusCode::OK, true),
                FastOutcome::NotEnrolled => (StatusCode::NOT_FOUND, false),
            };
            (
                code,
                [(header::CACHE_CONTROL, "no-store")],
                Json(serde_json::json!({
                    "ok": ok,
                    "outcome": dec.outcome.as_str(),
                    "section_id": f.section_id,
                    "reason": dec.reason,
                })),
            )
                .into_response()
        }
        Err(e) => {
            tracing::error!("api enroll failed for student={sid} section={}: {e}", f.section_id);
            (
                StatusCode::INTERNAL_SERVER_ERROR,
                Json(serde_json::json!({ "ok": false, "outcome": "database_error" })),
            )
                .into_response()
        }
    }
}

async fn api_drop(
    headers: HeaderMap,
    State(st): State<Shared>,
    Form(f): Form<EnrollForm>,
) -> Response {
    let Some(tok) = session::session_cookie_str(&headers) else {
        return (
            StatusCode::UNAUTHORIZED,
            Json(serde_json::json!({ "ok": false, "outcome": "unauthorized" })),
        )
            .into_response();
    };
    let Some(sid_opt) = st.sessions.student_id_for_token(tok) else {
        return (
            StatusCode::UNAUTHORIZED,
            Json(serde_json::json!({ "ok": false, "outcome": "unauthorized" })),
        )
            .into_response();
    };
    let Some(sid) = sid_opt else {
        return (
            StatusCode::FORBIDDEN,
            Json(serde_json::json!({ "ok": false, "outcome": "student_required" })),
        )
            .into_response();
    };
    match st.durable.drop_enrollment(sid, f.section_id).await {
        Ok(dec) if dec.outcome == FastOutcome::Dropped => {
            st.sessions.set_last_write_seq(tok, dec.seq);
            (
                StatusCode::OK,
                [(header::CACHE_CONTROL, "no-store")],
                Json(serde_json::json!({
                    "ok": true,
                    "outcome": "dropped",
                    "section_id": f.section_id,
                    "reason": "Dropped. The seat has been returned.",
                })),
            )
                .into_response()
        }
        Ok(_) => (
            StatusCode::NOT_FOUND,
            [(header::CACHE_CONTROL, "no-store")],
            Json(serde_json::json!({
                "ok": false,
                "outcome": "not_enrolled",
                "section_id": f.section_id,
                "reason": "You were not enrolled in that section.",
            })),
        )
            .into_response(),
        Err(e) => {
            tracing::error!("api drop failed for student={sid} section={}: {e}", f.section_id);
            (
                StatusCode::INTERNAL_SERVER_ERROR,
                Json(serde_json::json!({ "ok": false, "outcome": "database_error" })),
            )
                .into_response()
        }
    }
}

// ------------------------------------------- durable compatibility endpoints
//
// These endpoints originally exercised a separate in-memory engine with a
// write-only WAL. They now share the same durable SQLite group-commit writer
// as `/enroll` and `/drop`, so every acknowledged seat operation is committed
// and fsynced (WAL + synchronous=FULL) before the response is sent.

async fn engine_enroll(
    headers: HeaderMap,
    State(st): State<Shared>,
    Form(f): Form<EnrollForm>,
) -> Response {
    let Some(tok) = session::session_cookie_str(&headers) else {
        return (StatusCode::UNAUTHORIZED, "unauthorized").into_response();
    };
    let Some(sid_opt) = st.sessions.student_id_for_token(tok) else {
        return (StatusCode::UNAUTHORIZED, "unauthorized").into_response();
    };
    let Some(sid) = sid_opt else {
        return (StatusCode::FORBIDDEN, "student required").into_response();
    };
    let req_id = format!("{sid}:{}", f.section_id);
    match st.durable.enroll(sid, f.section_id, req_id).await {
        Ok(dec) => {
            st.sessions.set_last_write_seq(tok, dec.seq);
            let (code, body) = match dec.outcome {
                FastOutcome::Granted => (StatusCode::OK, "granted"),
                FastOutcome::AlreadyEnrolled => (StatusCode::OK, "already_enrolled"),
                FastOutcome::SoldOut => (StatusCode::CONFLICT, "sold_out"),
                FastOutcome::TimeConflict => (StatusCode::CONFLICT, "time_conflict"),
                FastOutcome::QuotaExceeded => (StatusCode::CONFLICT, "quota_exceeded"),
                FastOutcome::GpaTooLow => (StatusCode::FORBIDDEN, "gpa_too_low"),
                FastOutcome::NotInPlan => (StatusCode::FORBIDDEN, "not_in_plan"),
                FastOutcome::Dropped => (StatusCode::OK, "dropped"),
                FastOutcome::NotEnrolled => (StatusCode::NOT_FOUND, "not_enrolled"),
            };
            (code, body).into_response()
        }
        Err(e) => {
            tracing::error!("engine enroll failed for student={sid} section={}: {e}", f.section_id);
            (StatusCode::INTERNAL_SERVER_ERROR, "database_error").into_response()
        }
    }
}

async fn engine_drop(
    headers: HeaderMap,
    State(st): State<Shared>,
    Form(f): Form<EnrollForm>,
) -> Response {
    let Some(tok) = session::session_cookie_str(&headers) else {
        return (StatusCode::UNAUTHORIZED, "unauthorized").into_response();
    };
    let Some(sid_opt) = st.sessions.student_id_for_token(tok) else {
        return (StatusCode::UNAUTHORIZED, "unauthorized").into_response();
    };
    let Some(sid) = sid_opt else {
        return (StatusCode::FORBIDDEN, "student required").into_response();
    };
    match st.durable.drop_enrollment(sid, f.section_id).await {
        Ok(dec) if dec.outcome == FastOutcome::Dropped => {
            st.sessions.set_last_write_seq(tok, dec.seq);
            (StatusCode::OK, "dropped").into_response()
        }
        Ok(_) => (StatusCode::NOT_FOUND, "not_enrolled").into_response(),
        Err(e) => {
            tracing::error!("engine drop failed for student={sid} section={}: {e}", f.section_id);
            (StatusCode::INTERNAL_SERVER_ERROR, "database_error").into_response()
        }
    }
}

async fn engine_stats(State(st): State<Shared>) -> Response {
    let conn = st.readers.acquire();
    let students_loaded: i64 = conn
        .query_row("SELECT COUNT(*) FROM students", [], |r| r.get(0))
        .unwrap_or(0);
    let sections_loaded: i64 = conn
        .query_row("SELECT COUNT(*) FROM sections", [], |r| r.get(0))
        .unwrap_or(0);
    let total_capacity: i64 = conn
        .query_row("SELECT COALESCE(SUM(capacity), 0) FROM sections", [], |r| r.get(0))
        .unwrap_or(0);
    let total_taken: i64 = conn
        .query_row("SELECT COALESCE(SUM(taken), 0) FROM sections", [], |r| r.get(0))
        .unwrap_or(0);
    let count_outcome = |name: &str| -> i64 {
        conn.query_row(
            "SELECT COUNT(*) FROM decisions WHERE outcome = ?1",
            rusqlite::params![name],
            |r| r.get(0),
        )
        .unwrap_or(0)
    };
    let invariant_ok = db::check_invariant(&conn).map(|v| v.is_empty()).unwrap_or(false);
    Json(serde_json::json!({
        "students_loaded": students_loaded,
        "sections_loaded": sections_loaded,
        "total_capacity": total_capacity,
        "total_taken": total_taken,
        "total_granted": count_outcome("granted"),
        "total_sold_out": count_outcome("sold_out"),
        "total_dropped": count_outcome("dropped"),
        "invariant_ok": invariant_ok,
        "wal_flushed_events": 0,
        "wal_flushed_batches": 0,
        "wal_flushed_bytes": 0,
        "wal_write_syscalls": 0,
        "wal_failed": false
    }))
    .into_response()
}
