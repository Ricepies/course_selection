//! Server-rendered views.
//!
//! Everything here is HTML generated on the server and sent as a document. The
//! only JavaScript in the whole app is a ~40-line file that does progressive
//! enhancement: form submission via fetch so the page does not reload, and it
//! degrades to a normal form POST if JS is off. See `static/js/app.js`.
//!
//! Using server-rendered HTML rather than a client-side app is deliberate:
//! course selection is a forms-and-tables application, the state lives on the
//! server, and rendering it there means the page works with JS disabled, loads
//! in one round trip, and needs no client cache invalidation.

use crate::db::{DecisionRow, SectionView};
use crate::session::Session;
use crate::temporal::{describe_day, describe_weeks};
use maud::{html, Markup, DOCTYPE};

/// A tiny inline SVG favicon (graduation cap in the Material primary purple),
/// URL-encoded for a `data:` href. Keeps the page from requesting a missing
/// /favicon.ico and gives the tab an identity.
const FAVICON: &str = "%3Csvg xmlns='http://www.w3.org/2000/svg' viewBox='0 0 24 24'%3E%3Cpath fill='%236750a4' d='M12 3 1 9l11 6 9-4.91V17h2V9L12 3zM5 13.18v4L12 21l7-3.82v-4L12 17l-7-3.82z'/%3E%3C/svg%3E";

/// The shared page shell: head, import map for Material Web, top app bar.
pub fn shell(title: &str, sess: Option<&Session>, body: Markup) -> Markup {
    html! {
        (DOCTYPE)
        html lang="en" {
            head {
                meta charset="utf-8";
                meta name="viewport" content="width=device-width, initial-scale=1";
                meta name="description" content="Course selection: choose your compulsory and elective sections, see your timetable, and enrol in a seat-limited class." {};
                title { (title) " · Course Selection" }
                link rel="stylesheet" href="/static/css/app.css";
                // Inline SVG favicon: avoids a 404 for /favicon.ico and needs no
                // extra request. A graduation-cap glyph in the primary colour.
                link rel="icon" type="image/svg+xml" href=(format!("data:image/svg+xml,{}", FAVICON));
                // Material Web components are ES modules with bare specifiers,
                // so they need an import map. Vendored locally: no CDN, no build.
                script type="importmap" {
                    (maud::PreEscaped(r#"{"imports":{
                        "lit":"/static/vendor/lit/index.js",
                        "lit/":"/static/vendor/lit/",
                        "lit-element":"/static/vendor/lit-element/lit-element.js",
                        "lit-element/":"/static/vendor/lit-element/",
                        "lit-html":"/static/vendor/lit-html/lit-html.js",
                        "lit-html/":"/static/vendor/lit-html/",
                        "@lit/reactive-element":"/static/vendor/reactive-element/reactive-element.js",
                        "@lit/reactive-element/":"/static/vendor/reactive-element/",
                        "tslib":"/static/vendor/tslib/tslib.es6.mjs"
                    }}"#))
                }
                script type="module" src="/static/js/md.js" {}
                // Progressive enhancement only; the app is fully usable without it.
                script src="/static/js/app.js" defer {}
            }
            body {
                header .appbar {
                    div .appbar-inner {
                        a .brand href="/" { "Course Selection" }
                        @if let Some(s) = sess {
                            nav .appbar-nav {
                                @if s.role == "student" {
                                    a .navlink href="/student" { "My courses" }
                                } @else {
                                    a .navlink href="/admin" { "Admin" }
                                }
                                span .who { (s.display_name) }
                                form method="post" action="/logout" .inline {
                                    button .linkbtn type="submit" { "Sign out" }
                                }
                            }
                        }
                    }
                }
                main .page { (body) }
            }
        }
    }
}

pub fn login_page(error: Option<&str>) -> Markup {
    html! {
        div .login-wrap {
            section .login-card {
                h1 .headline { "Sign in" }
                p .sub { "Use the account issued by your registry office." }
                @if let Some(e) = error { p .error role="alert" { (e) } }
                form method="post" action="/login" .stack {
                    md-filled-text-field name="username" label="Username"
                        type="text" required autocomplete="username" {}
                    md-filled-text-field name="password" label="Password"
                        type="password" required autocomplete="current-password" {}
                    md-filled-button type="submit" { "Sign in" }
                }
                div .hint {
                    p { strong { "Demo accounts" } }
                    ul {
                        li { "student — " code { "alice" } " / " code { "student123" } }
                        li { "student — " code { "bob" } " / " code { "student123" } }
                        li { "admin — " code { "admin" } " / " code { "admin123" } }
                    }
                }
            }
        }
    }
}

/// One section as a card. Shared by the student and admin views.
pub fn section_card(s: &SectionView, action: Option<Markup>, enrolled: bool) -> Markup {
    let seats_left = s.capacity - s.taken;
    let when = format!(
        "{} · periods {}-{} · {}",
        describe_day(s.day),
        s.period_lo,
        s.period_hi,
        describe_weeks(s.week_lo, s.week_hi, s.weeks_odd, s.weeks_even)
    );
    html! {
        md-outlined-card .section-card data-section=(s.section_id) {
            div .card-body {
                div .card-head {
                    div {
                        span .code { (s.course_code) }
                        h3 .title { (s.course_title) }
                    }
                    @if enrolled {
                        span .badge .badge-ok { "Enrolled" }
                    } @else if seats_left <= 0 {
                        span .badge .badge-full { "Full" }
                    } @else {
                        span .badge { (seats_left) " left" }
                    }
                }
                dl .meta {
                    div { dt { "Teacher" } dd { (s.teacher) } }
                    div { dt { "Where" } dd { (s.location) } }
                    div { dt { "When" } dd { (when) } }
                    div { dt { "Credits" } dd { (s.credits) } }
                    @if s.kind == "elective" && s.min_gpa > 0.0 {
                        div { dt { "Min GPA" } dd { (format!("{:.2}", s.min_gpa)) } }
                    }
                }
                div .card-foot { (action.unwrap_or(html! {})) }
            }
        }
    }
}

pub fn student_page(
    flash: Option<(String, String)>,
    sess: &Session,
    gpa: f64,
    tags: &[(i64, String)],
    required: &[SectionView],
    electives: &[SectionView],
    enrolled: &[SectionView],
    quota: i64,
    electives_used: i64,
) -> Markup {
    let enrolled_ids: Vec<i64> = enrolled.iter().map(|s| s.section_id).collect();
    let is_enrolled = |id: i64| enrolled_ids.contains(&id);
    let total_credits: i64 = enrolled.iter().map(|s| s.credits).sum();

    html! {
        div .page-head {
            div {
                h1 .headline { "Welcome, " (sess.display_name) }
                p .sub {
                    "GPA " (format!("{:.2}", gpa))
                    " · " (total_credits) " credits enrolled"
                    @if quota > 0 {
                        " · electives " (electives_used) "/" (quota)
                    }
                    @for (_, name) in tags { " · " span .tag { (name) } }
                }
            }
        }

        @if let Some((kind, text)) = flash {
            // One-shot banner, carried per-session (not per-thread) so it
            // survives the redirect from the POST that set it.
            div class=(format!("banner banner-{}", kind)) role="status" { (text) }
        }

        section .group {
            h2 .section-title { "Compulsory courses" }
            @if required.is_empty() {
                p .muted { "No compulsory courses are set for your cohort yet." }
            }
            div .grid {
                @for s in required {
                    (section_card(s, Some(html! {
                        @if is_enrolled(s.section_id) {
                            form method="post" action="/drop" .inline data-drop {
                                input type="hidden" name="section_id" value=(s.section_id);
                                md-outlined-button type="submit" { "Drop" }
                            }
                        } @else {
                            form method="post" action="/enroll" .inline data-enroll {
                                input type="hidden" name="section_id" value=(s.section_id);
                                md-filled-button type="submit"
                                    disabled[s.capacity - s.taken <= 0] { "Enroll" }
                            }
                        }
                    }), is_enrolled(s.section_id)))
                }
            }
        }

        section .group {
            h2 .section-title { "Elective courses" }
            @if quota > 0 {
                p .muted { "Choose up to " (quota) " electives. You have chosen " (electives_used) "." }
            }
            @if electives.is_empty() {
                p .muted { "No electives are offered for your cohort yet." }
            }
            div .grid {
                @for s in electives {
                    (section_card(s, Some(html! {
                        @if is_enrolled(s.section_id) {
                            form method="post" action="/drop" .inline data-drop {
                                input type="hidden" name="section_id" value=(s.section_id);
                                md-outlined-button type="submit" { "Drop" }
                            }
                        } @else {
                            form method="post" action="/enroll" .inline data-enroll {
                                input type="hidden" name="section_id" value=(s.section_id);
                                md-filled-button type="submit"
                                    disabled[s.capacity - s.taken <= 0] { "Enroll" }
                            }
                        }
                    }), is_enrolled(s.section_id)))
                }
            }
        }

        section .group {
            h2 .section-title { "My timetable" }
            @if enrolled.is_empty() {
                p .muted { "You have not enrolled in anything yet." }
            } @else {
                (timetable(enrolled))
            }
        }
    }
}

/// A simple week grid. Pure HTML/CSS -- a table is the honest representation of
/// a timetable and it degrades perfectly.
pub fn timetable(sections: &[SectionView]) -> Markup {
    // periods 1..8 is the usual teaching day; widen if data needs it.
    let max_period = sections.iter().map(|s| s.period_hi).max().unwrap_or(6).max(6);
    // Mon..Fri by default; widen to include Sat/Sun if any enrolled section meets then.
    let num_days = if sections.iter().any(|s| s.day >= 5) { 7u8 } else { 5u8 };
    html! {
        div .timetable-scroll {
            table .timetable {
                thead {
                    tr {
                        th { "Period" }
                        @for d in 0..num_days { th { (describe_day(d)) } }
                    }
                }
                tbody {
                    @for p in 1..=max_period {
                        tr {
                            th scope="row" { (p) }
                            @for d in 0..num_days {
                                td {
                                    @for s in sections.iter().filter(|s| s.day == d && s.period_lo <= p && p <= s.period_hi) {
                                        div .cell {
                                            span .cell-code { (s.course_code) }
                                            span .cell-room { (s.location) }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }
}

// --------------------------------------------------------------- admin views

pub fn admin_page(
    flash: Option<(String, String)>,
    tags: &[(i64, String, i64)],
    students: &[(i64, String, String, f64, String)],
    sections: &[(i64, String, String, String, String, i64, i64)],
    decisions: &[DecisionRow],
    invariant_bad: &[(i64, i64, i64)],
) -> Markup {
    html! {
        div .page-head {
            div {
                h1 .headline { "Administration" }
                p .sub { "Manage cohorts, their course plans, and the catalogue." }
            }
            @if invariant_bad.is_empty() {
                span .badge .badge-ok { "Seat invariant OK" }
            } @else {
                span .badge .badge-full { "Invariant drift (" (invariant_bad.len()) ")" }
            }
        }

        @if !invariant_bad.is_empty() {
            div .banner .banner-warn role="alert" {
                "Seat-count invariant violated for section IDs: "
                @for (i, (id, taken, actual)) in invariant_bad.iter().enumerate() {
                    @if i > 0 { ", " }
                    "#" (id) " (taken=" (taken) ", rows=" (actual) ")"
                }
            }
        }

        @if let Some((kind, text)) = flash {
            div class=(format!("banner banner-{}", kind)) role="status" { (text) }
        }

        section .group {
            h2 .section-title { "Cohorts (tags)" }
            p .muted {
                "A cohort groups students who take the same courses. Tag students, then "
                "enter the course plan once for the whole cohort."
            }
            div .table-wrap {
                table .data {
                    thead { tr { th { "Cohort" } th { "Students" } th {} } }
                    tbody {
                        @for (id, name, count) in tags {
                            tr {
                                td { strong { (name) } }
                                td { (count) }
                                td {
                                    div .row-form {
                                        a href=(format!("/admin/tag/{id}")) { "Open plan →" }
                                        form method="post" action=(format!("/admin/tag/{id}/delete")) .inline {
                                            button .linkbtn type="submit" { "Delete" }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
            form method="post" action="/admin/tag" .row-form {
                md-filled-text-field name="name" label="New cohort name" required {}
                md-outlined-text-field name="description" label="Description" {}
                md-filled-button type="submit" { "Create cohort" }
            }
        }

        section .group {
            h2 .section-title { "Students" }
            p .muted { "Assign or remove each student from a cohort. A student may belong to several." }
            div .table-wrap {
                table .data {
                    thead { tr {
                        th { "Student no." } th { "Name" } th { "GPA" }
                        th { "Cohorts" } th { "Cohort membership" }
                    } }
                    tbody {
                        @for (sid, sno, name, gpa, taglist) in students {
                            tr {
                                td { code { (sno) } }
                                td { (name) }
                                td {
                                    form method="post" action=(format!("/admin/student/{sid}/gpa")) .inline-num-form {
                                        input .num-input type="number" name="gpa" min="0" max="5" step="0.01" value=(format!("{:.2}", gpa)) aria-label=(format!("GPA for {name}"));
                                        button .linkbtn type="submit" { "Save" }
                                    }
                                }
                                td { (taglist) }
                                td {
                                    form method="post" action=(format!("/admin/student/{sid}/tag")) .row-form {
                                        // Material's md-outlined-select does NOT auto-pick the first
                                        // option the way a native <select> does -- with nothing selected
                                        // it renders an empty box. Pre-select the first option with a
                                        // server-rendered `selected` attribute so the control shows a
                                        // value immediately (verified: selected attr -> value set).
                                        md-outlined-select name="tag_id" label="Cohort" required {
                                            @for (i, (tid, tname, _)) in tags.iter().enumerate() {
                                                md-select-option value=(tid) selected[i == 0] {
                                                    div slot="headline" { (tname) }
                                                }
                                            }
                                        }
                                        md-text-button type="submit" { "Add" }
                                        // Native button so `formaction` works without JS (`md-text-button`
                                        // does not forward the `formaction` attribute).
                                        button .linkbtn type="submit" formaction=(format!("/admin/student/{sid}/tag/remove")) { "Remove" }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }

        section .group {
            h2 .section-title { "Sections" }
            div .table-wrap {
                table .data {
                    thead { tr {
                        th { "Code" } th { "Title" } th { "Teacher" }
                        th { "Time" } th { "Seats" }
                    } }
                    tbody {
                        @for (sec_id, code, title, teacher, when, taken, cap) in sections {
                            tr {
                                td { code { (code) } }
                                td { (title) }
                                td { (teacher) }
                                td { (when) }
                                td {
                                    form method="post" action=(format!("/admin/section/{sec_id}/capacity")) .inline-num-form {
                                        span { (taken) " / " }
                                        input .num-input type="number" name="capacity" min=(taken) value=(cap) aria-label=(format!("Capacity for {code}"));
                                        button .linkbtn type="submit" { "Save" }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }

        section .group {
            h2 .section-title { "Recent decisions" }
            p .muted { "Audit log of the most recent enrollment and drop decisions." }
            @if decisions.is_empty() {
                p .muted { "No decisions recorded yet." }
            } @else {
                div .table-wrap {
                    table .data {
                        thead { tr {
                            th { "Time" } th { "Student" } th { "Course" }
                            th { "Outcome" } th { "Detail" }
                        } }
                        tbody {
                            @for d in decisions {
                                tr {
                                    td { (d.at) }
                                    td { code { (d.student_no) } }
                                    td { code { (d.course_code) } }
                                    td {
                                        @let cls = match d.outcome.as_str() {
                                            "granted" => "badge badge-ok",
                                            "dropped" => "badge",
                                            _ => "badge badge-full",
                                        };
                                        span class=(cls) { (d.outcome) }
                                    }
                                    td { (d.reason) }
                                }
                            }
                        }
                    }
                }
            }
        }
    }
}

/// The plan editor for one cohort: batch-enter sections for the whole tag.
pub fn tag_plan_page(flash: Option<(String, String)>, tag_id: i64, tag_name: &str, plan: &[SectionView], courses: &[(i64, String, String)]) -> Markup {
    html! {
        div .page-head {
            div {
                h1 .headline { (tag_name) }
                p .sub { "Course plan for this cohort. Every student with this tag sees these sections." }
            }
            a .back href="/admin" { "← All cohorts" }
        }

        @if let Some((kind, text)) = flash {
            div class=(format!("banner banner-{}", kind)) role="status" { (text) }
        }

        section .group {
            h2 .section-title { "Current plan" }
            @if plan.is_empty() {
                p .muted { "Nothing in the plan yet." }
            } @else {
                div .table-wrap {
                    table .data {
                        thead { tr {
                            th { "Code" } th { "Title" } th { "Teacher" }
                            th { "Time" } th { "Kind" } th { "Quota" } th { "Min GPA" } th {}
                        } }
                        tbody {
                            @for s in plan {
                                tr {
                                    td { code { (s.course_code) } }
                                    td { (s.course_title) }
                                    td { (s.teacher) }
                                    td {
                                        (describe_day(s.day)) " " (s.period_lo) "-" (s.period_hi)
                                        " · " (describe_weeks(s.week_lo, s.week_hi, s.weeks_odd, s.weeks_even))
                                    }
                                    td {
                                        @if s.kind == "required" {
                                            span .badge .badge-req { "Compulsory" }
                                        } @else {
                                            span .badge .badge-elec { "Elective" }
                                        }
                                    }
                                    td { (if s.kind == "elective" { s.quota.to_string() } else { "—".into() }) }
                                    td { (if s.kind == "elective" && s.min_gpa > 0.0 { format!("{:.2}", s.min_gpa) } else { "—".into() }) }
                                    td {
                                        form method="post" action=(format!("/admin/tag/{tag_id}/plan/remove")) .inline {
                                            input type="hidden" name="section_id" value=(s.section_id);
                                            md-text-button type="submit" { "Remove" }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }

        section .group {
            h2 .section-title { "Add to plan" }
            p .muted {
                "Pick a section and whether it is compulsory or an elective. This applies to "
                "every student in the cohort at once."
            }
            form method="post" action=(format!("/admin/tag/{tag_id}/plan/add")) .plan-form {
                md-outlined-select name="section_id" label="Section" required {
                    @for (i, (id, code, title)) in courses.iter().enumerate() {
                        md-select-option value=(id) selected[i == 0] {
                            div slot="headline" { (code) " — " (title) }
                        }
                    }
                }
                md-outlined-select name="kind" label="Kind" required {
                    md-select-option value="required" selected { div slot="headline" { "Compulsory" } }
                    md-select-option value="elective" { div slot="headline" { "Elective" } }
                }
                md-outlined-text-field name="quota" label="Elective quota (0 for compulsory)"
                    type="number" value="0" {}
                md-outlined-text-field name="min_gpa" label="Minimum GPA (0 for none)"
                    type="number" step="0.01" value="0" {}
                md-filled-button type="submit" { "Add to plan" }
            }
        }

        section .group {
            h2 .section-title { "Batch import" }
            p .muted {
                "Paste one section per line (pipe-separated). All lines are validated first and "
                "imported in a single transaction, so any error leaves the database unchanged."
            }
            p .muted {
                code { "code | title | credits | teacher | capacity | location | day | periods | weeks | kind | quota | min_gpa" }
            }
            form method="post" action=(format!("/admin/tag/{tag_id}/plan/batch")) .batch-form {
                textarea .batch-input name="lines" rows="6" placeholder="# code | title | credits | teacher | capacity | location | day | periods | weeks | kind | quota | min_gpa
CS201 | Algorithms | 4 | Dr. Ada | 60 | Hall A | Mon | 1-2 | 1-16 odd | required | 0 | 0
CS202 | Databases | 3 | Prof. Hopper | 40 | Lab 1 | Wed | 3-4 | 1-16 even | elective | 1 | 3.0" {}
                md-filled-button type="submit" { "Import batch" }
            }
        }
    }
}
