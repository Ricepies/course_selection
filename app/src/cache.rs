//! Cached, pre-rendered cohort catalog fragments for `GET /student`.
//!
//! For a 200-section university catalog, ~95% of every `GET /student` HTML page
//! is identical across all students in the same cohort (course code, title,
//! teacher, room, meeting time, credits, min GPA). Only the seat badge, the
//! enroll/drop button, the flash banner, and the student's timetable change.
//!
//! Caching the immutable metadata and pre-escaped HTML fragments per section
//! (invalidated on every `POST /admin/*` mutation) eliminates the 4-table
//! SQLite JOIN + `GROUP BY` + `ORDER BY`, 1,000+ heap `String` allocations, and
//! 200 Maud renders on every student page load, while emitting identical HTML.

use std::collections::HashMap;
use std::fmt::Write as _;
use std::sync::RwLock;

use rusqlite::Connection;

use crate::temporal::{describe_day, describe_weeks};

fn push_escaped(out: &mut String, s: &str) {
    for ch in s.chars() {
        match ch {
            '&' => out.push_str("&amp;"),
            '<' => out.push_str("&lt;"),
            '>' => out.push_str("&gt;"),
            '"' => out.push_str("&quot;"),
            '\'' => out.push_str("&#39;"),
            _ => out.push(ch),
        }
    }
}

pub struct CachedSection {
    pub section_id: i64,
    pub course_code_esc: String,
    pub location_esc: String,
    pub credits: i64,
    pub capacity: i64,
    pub day: u8,
    pub period_lo: u8,
    pub period_hi: u8,
    /// `<md-outlined-card ...><div class="card-head">...` up to the badge.
    pub html_before_badge: String,
    /// `</div><dl class="meta">...</dl>` up to optional Min GPA / `<div class="card-foot">`.
    pub html_meta_prefix: String,
    /// Pre-rendered drop form HTML for this section.
    pub html_drop_btn: String,
    /// Pre-rendered enabled enroll form HTML for this section.
    pub html_enroll_btn_open: String,
    /// Pre-rendered disabled enroll form HTML for this section.
    pub html_enroll_btn_full: String,
}

#[derive(Clone, Copy)]
pub struct TagPlanItem {
    pub sec_idx: usize,
    pub is_required: bool,
    pub quota: i64,
    pub min_gpa: f64,
}

pub struct CatalogSnapshot {
    pub sections: Vec<CachedSection>,
    pub sec_idx_by_id: HashMap<i64, usize>,
    pub tag_names_esc: HashMap<i64, String>,
    /// Tag ID -> plan items ordered by `kind DESC, course_code ASC`.
    pub plans_by_tag: HashMap<i64, Vec<TagPlanItem>>,
}

impl CatalogSnapshot {
    pub fn load(conn: &Connection) -> rusqlite::Result<Self> {
        let mut sections = Vec::new();
        let mut sec_idx_by_id = HashMap::new();
        {
            let mut stmt = conn.prepare(
                "SELECT sec.id, c.code, c.title, c.credits, t.name, sec.location,
                        sec.day, sec.period_lo, sec.period_hi,
                        sec.week_lo, sec.week_hi, sec.weeks_odd, sec.weeks_even,
                        sec.capacity
                   FROM sections sec
                   JOIN courses c ON c.id = sec.course_id
                   JOIN teachers t ON t.id = sec.teacher_id
                  ORDER BY sec.id",
            )?;
            let rows = stmt.query_map([], |r| {
                Ok((
                    r.get::<_, i64>(0)?,
                    r.get::<_, String>(1)?,
                    r.get::<_, String>(2)?,
                    r.get::<_, i64>(3)?,
                    r.get::<_, String>(4)?,
                    r.get::<_, String>(5)?,
                    r.get::<_, u8>(6)?,
                    r.get::<_, u8>(7)?,
                    r.get::<_, u8>(8)?,
                    r.get::<_, u32>(9)?,
                    r.get::<_, u32>(10)?,
                    r.get::<_, i64>(11)? == 1,
                    r.get::<_, i64>(12)? == 1,
                    r.get::<_, i64>(13)?,
                ))
            })?;
            for row in rows {
                let (id, code, title, credits, teacher, loc, day, plo, phi, wlo, whi, odd, even, cap) = row?;
                let mut code_esc = String::with_capacity(code.len());
                push_escaped(&mut code_esc, &code);
                let mut loc_esc = String::with_capacity(loc.len());
                push_escaped(&mut loc_esc, &loc);
                let when = format!(
                    "{} · periods {}-{} · {}",
                    describe_day(day),
                    plo,
                    phi,
                    describe_weeks(wlo, whi, odd, even)
                );

                let mut html_before_badge = String::with_capacity(192);
                let _ = write!(
                    html_before_badge,
                    "<md-outlined-card class=\"section-card\" data-section=\"{id}\"><div class=\"card-body\"><div class=\"card-head\"><div><span class=\"code\">{code_esc}</span><h3 class=\"title\">"
                );
                push_escaped(&mut html_before_badge, &title);
                html_before_badge.push_str("</h3></div>");

                let mut html_meta_prefix = String::with_capacity(256);
                html_meta_prefix.push_str("</div><dl class=\"meta\"><div><dt>Teacher</dt><dd>");
                push_escaped(&mut html_meta_prefix, &teacher);
                let _ = write!(
                    html_meta_prefix,
                    "</dd></div><div><dt>Where</dt><dd>{loc_esc}</dd></div><div><dt>When</dt><dd>"
                );
                push_escaped(&mut html_meta_prefix, &when);
                let _ = write!(
                    html_meta_prefix,
                    "</dd></div><div><dt>Credits</dt><dd>{credits}</dd></div>"
                );

                let html_drop_btn = format!(
                    "<form method=\"post\" action=\"/drop\" class=\"inline\" data-drop><input type=\"hidden\" name=\"section_id\" value=\"{id}\"><md-outlined-button type=\"submit\">Drop</md-outlined-button></form></div></div></md-outlined-card>"
                );
                let html_enroll_btn_open = format!(
                    "<form method=\"post\" action=\"/enroll\" class=\"inline\" data-enroll><input type=\"hidden\" name=\"section_id\" value=\"{id}\"><md-filled-button type=\"submit\">Enroll</md-filled-button></form></div></div></md-outlined-card>"
                );
                let html_enroll_btn_full = format!(
                    "<form method=\"post\" action=\"/enroll\" class=\"inline\" data-enroll><input type=\"hidden\" name=\"section_id\" value=\"{id}\"><md-filled-button type=\"submit\" disabled>Enroll</md-filled-button></form></div></div></md-outlined-card>"
                );

                let idx = sections.len();
                sec_idx_by_id.insert(id, idx);
                sections.push(CachedSection {
                    section_id: id,
                    course_code_esc: code_esc,
                    location_esc: loc_esc,
                    credits,
                    capacity: cap,
                    day,
                    period_lo: plo,
                    period_hi: phi,
                    html_before_badge,
                    html_meta_prefix,
                    html_drop_btn,
                    html_enroll_btn_open,
                    html_enroll_btn_full,
                });
            }
        }

        let mut tag_names_esc = HashMap::new();
        {
            let mut stmt = conn.prepare("SELECT id, name FROM tags")?;
            let rows = stmt.query_map([], |r| Ok((r.get::<_, i64>(0)?, r.get::<_, String>(1)?)))?;
            for row in rows {
                let (id, name) = row?;
                let mut esc = String::with_capacity(name.len());
                push_escaped(&mut esc, &name);
                tag_names_esc.insert(id, esc);
            }
        }

        let mut plans_by_tag: HashMap<i64, Vec<TagPlanItem>> = HashMap::new();
        {
            let mut stmt = conn.prepare(
                "SELECT tp.tag_id, tp.section_id, tp.kind, tp.quota, tp.min_gpa
                   FROM tag_plan tp
                   JOIN sections sec ON sec.id = tp.section_id
                   JOIN courses c ON c.id = sec.course_id
                  ORDER BY tp.tag_id, tp.kind DESC, c.code",
            )?;
            let rows = stmt.query_map([], |r| {
                Ok((
                    r.get::<_, i64>(0)?,
                    r.get::<_, i64>(1)?,
                    r.get::<_, String>(2)?,
                    r.get::<_, i64>(3)?,
                    r.get::<_, f64>(4)?,
                ))
            })?;
            for row in rows {
                let (tag_id, sec_id, kind, quota, min_gpa) = row?;
                if let Some(&sec_idx) = sec_idx_by_id.get(&sec_id) {
                    plans_by_tag.entry(tag_id).or_default().push(TagPlanItem {
                        sec_idx,
                        is_required: kind == "required",
                        quota,
                        min_gpa,
                    });
                }
            }
        }

        Ok(Self { sections, sec_idx_by_id, tag_names_esc, plans_by_tag })
    }

    /// Render the student main body HTML directly using cached card fragments.
    #[allow(clippy::too_many_arguments)]
    pub fn render_student_body(
        &self,
        flash: Option<(String, String)>,
        display_name: &str,
        gpa: f64,
        tag_ids: &[i64],
        enrolled_ids: &[i64],
        taken_by_idx: &[i64],
        quota: i64,
        electives_used: i64,
    ) -> String {
        // Merge plans across the student's tags (`required` wins over `elective`).
        let mut req_items: Vec<(usize, f64)> = Vec::new();
        let mut elec_items: Vec<(usize, f64)> = Vec::new();
        if tag_ids.len() == 1 {
            if let Some(items) = self.plans_by_tag.get(&tag_ids[0]) {
                for item in items {
                    if item.is_required {
                        req_items.push((item.sec_idx, item.min_gpa));
                    } else {
                        elec_items.push((item.sec_idx, item.min_gpa));
                    }
                }
            }
        } else {
            let mut seen: HashMap<usize, (bool, f64)> = HashMap::new();
            for tid in tag_ids {
                if let Some(items) = self.plans_by_tag.get(tid) {
                    for item in items {
                        let e = seen.entry(item.sec_idx).or_insert((item.is_required, item.min_gpa));
                        if item.is_required { e.0 = true; }
                        if item.min_gpa < e.1 { e.1 = item.min_gpa; }
                    }
                }
            }
            for (idx, (is_req, min_gpa)) in seen {
                if is_req {
                    req_items.push((idx, min_gpa));
                } else {
                    elec_items.push((idx, min_gpa));
                }
            }
            req_items.sort_by(|a, b| self.sections[a.0].course_code_esc.cmp(&self.sections[b.0].course_code_esc));
            elec_items.sort_by(|a, b| self.sections[a.0].course_code_esc.cmp(&self.sections[b.0].course_code_esc));
        }

        let mut enrolled_secs: Vec<&CachedSection> = Vec::with_capacity(enrolled_ids.len());
        let mut total_credits = 0i64;
        for &sid in enrolled_ids {
            if let Some(&idx) = self.sec_idx_by_id.get(&sid) {
                let s = &self.sections[idx];
                total_credits += s.credits;
                enrolled_secs.push(s);
            }
        }

        let mut out = String::with_capacity(
            1024 + (req_items.len() + elec_items.len()) * 580,
        );
        out.push_str("<div class=\"page-head\"><div><h1 class=\"headline\">Welcome, ");
        push_escaped(&mut out, display_name);
        let _ = write!(out, "</h1><p class=\"sub\">GPA {gpa:.2} · {total_credits} credits enrolled");
        if quota > 0 {
            let _ = write!(out, " · electives {electives_used}/{quota}");
        }
        for tid in tag_ids {
            if let Some(name_esc) = self.tag_names_esc.get(tid) {
                out.push_str(" · <span class=\"tag\">");
                out.push_str(name_esc);
                out.push_str("</span>");
            }
        }
        out.push_str("</p></div></div>");

        if let Some((kind, text)) = flash {
            out.push_str("<div class=\"banner banner-");
            push_escaped(&mut out, &kind);
            out.push_str("\" role=\"status\">");
            push_escaped(&mut out, &text);
            out.push_str("</div>");
        }

        let push_card = |out: &mut String, idx: usize, is_elective: bool, min_gpa: f64| {
            let s = &self.sections[idx];
            let is_enr = enrolled_ids.contains(&s.section_id);
            let taken = taken_by_idx.get(idx).copied().unwrap_or(0);
            let left = s.capacity - taken;
            out.push_str(&s.html_before_badge);
            if is_enr {
                out.push_str("<span class=\"badge badge-ok\">Enrolled</span>");
            } else if left <= 0 {
                out.push_str("<span class=\"badge badge-full\">Full</span>");
            } else {
                let _ = write!(out, "<span class=\"badge\">{left} left</span>");
            }
            out.push_str(&s.html_meta_prefix);
            if is_elective && min_gpa > 0.0 {
                let _ = write!(out, "<div><dt>Min GPA</dt><dd>{min_gpa:.2}</dd></div>");
            }
            out.push_str("</dl><div class=\"card-foot\">");
            if is_enr {
                out.push_str(&s.html_drop_btn);
            } else if left <= 0 {
                out.push_str(&s.html_enroll_btn_full);
            } else {
                out.push_str(&s.html_enroll_btn_open);
            }
        };

        out.push_str("<section class=\"group\"><h2 class=\"section-title\">Compulsory courses</h2>");
        if req_items.is_empty() {
            out.push_str("<p class=\"muted\">No compulsory courses are set for your cohort yet.</p>");
        }
        out.push_str("<div class=\"grid\">");
        for &(idx, min_gpa) in &req_items {
            push_card(&mut out, idx, false, min_gpa);
        }
        out.push_str("</div></section>");

        out.push_str("<section class=\"group\"><h2 class=\"section-title\">Elective courses</h2>");
        if quota > 0 {
            let _ = write!(
                out,
                "<p class=\"muted\">Choose up to {quota} electives. You have chosen {electives_used}.</p>"
            );
        }
        if elec_items.is_empty() {
            out.push_str("<p class=\"muted\">No electives are offered for your cohort yet.</p>");
        }
        out.push_str("<div class=\"grid\">");
        for &(idx, min_gpa) in &elec_items {
            push_card(&mut out, idx, true, min_gpa);
        }
        out.push_str("</div></section>");

        out.push_str("<section class=\"group\"><h2 class=\"section-title\">My timetable</h2>");
        if enrolled_secs.is_empty() {
            out.push_str("<p class=\"muted\">You have not enrolled in anything yet.</p>");
        } else {
            let max_period = enrolled_secs.iter().map(|s| s.period_hi).max().unwrap_or(6).max(6);
            let num_days: u8 = if enrolled_secs.iter().any(|s| s.day >= 5) { 7 } else { 5 };
            out.push_str("<div class=\"timetable-scroll\"><table class=\"timetable\"><thead><tr><th>Period</th>");
            for d in 0..num_days {
                let _ = write!(out, "<th>{}</th>", describe_day(d));
            }
            out.push_str("</tr></thead><tbody>");
            for p in 1..=max_period {
                let _ = write!(out, "<tr><th scope=\"row\">{p}</th>");
                for d in 0..num_days {
                    out.push_str("<td>");
                    for s in enrolled_secs.iter().filter(|s| s.day == d && s.period_lo <= p && p <= s.period_hi) {
                        out.push_str("<div class=\"cell\"><span class=\"cell-code\">");
                        out.push_str(&s.course_code_esc);
                        out.push_str("</span><span class=\"cell-room\">");
                        out.push_str(&s.location_esc);
                        out.push_str("</span></div>");
                    }
                    out.push_str("</td>");
                }
                out.push_str("</tr>");
            }
            out.push_str("</tbody></table></div>");
        }
        out.push_str("</section>");
        out
    }
}

pub struct CatalogCache {
    inner: RwLock<Option<std::sync::Arc<CatalogSnapshot>>>,
}

impl Default for CatalogCache {
    fn default() -> Self {
        Self::new()
    }
}

impl CatalogCache {
    pub fn new() -> Self {
        Self { inner: RwLock::new(None) }
    }

    pub fn invalidate(&self) {
        *self.inner.write().unwrap() = None;
    }

    pub fn get_or_load(&self, conn: &Connection) -> rusqlite::Result<std::sync::Arc<CatalogSnapshot>> {
        if let Some(snap) = self.inner.read().unwrap().as_ref() {
            return Ok(snap.clone());
        }
        let snap = std::sync::Arc::new(CatalogSnapshot::load(conn)?);
        *self.inner.write().unwrap() = Some(snap.clone());
        Ok(snap)
    }
}
