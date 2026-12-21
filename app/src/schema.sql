-- Course selection schema.
--
-- The central organisational idea is the *tag*: a tag groups students who take
-- the same set of courses (e.g. "CS-2024-Class-A"). An administrator tags
-- students, then enters the course plan for that tag once. Every student with
-- the tag sees that plan. This is what makes batch entry tractable instead of
-- entering courses per student.

PRAGMA journal_mode = WAL;
PRAGMA synchronous = FULL;
PRAGMA busy_timeout = 5000;
PRAGMA temp_store = MEMORY;
PRAGMA cache_size = -16000;
PRAGMA foreign_keys = ON;

-- ---------------------------------------------------------------- people

CREATE TABLE IF NOT EXISTS users (
    id            INTEGER PRIMARY KEY,
    username      TEXT NOT NULL UNIQUE,
    -- Argon2id hash. Never a plaintext password.
    pw_hash       TEXT NOT NULL,
    role          TEXT NOT NULL CHECK (role IN ('student', 'admin')),
    display_name  TEXT NOT NULL,
    created_at    TEXT NOT NULL DEFAULT (datetime('now'))
);

CREATE TABLE IF NOT EXISTS students (
    id          INTEGER PRIMARY KEY,
    user_id     INTEGER NOT NULL UNIQUE REFERENCES users(id) ON DELETE CASCADE,
    student_no  TEXT NOT NULL UNIQUE,
    -- Cumulative GPA on a 0..5 scale, used for elective eligibility.
    gpa         REAL NOT NULL DEFAULT 0 CHECK (gpa >= 0 AND gpa <= 5)
);

-- A tag is a cohort. Students sharing a tag share a course plan.
CREATE TABLE IF NOT EXISTS tags (
    id          INTEGER PRIMARY KEY,
    name        TEXT NOT NULL UNIQUE,
    description TEXT NOT NULL DEFAULT ''
);

CREATE TABLE IF NOT EXISTS student_tags (
    student_id  INTEGER NOT NULL REFERENCES students(id) ON DELETE CASCADE,
    tag_id      INTEGER NOT NULL REFERENCES tags(id) ON DELETE CASCADE,
    PRIMARY KEY (student_id, tag_id)
);

-- --------------------------------------------------------------- courses

-- A *course* is the catalogue entry (e.g. "Linear Algebra").
-- A *section* is one offering of it by one teacher at one time.
-- Seats live on the section, because that is what fills up.
CREATE TABLE IF NOT EXISTS courses (
    id          INTEGER PRIMARY KEY,
    code        TEXT NOT NULL UNIQUE,
    title       TEXT NOT NULL,
    credits     INTEGER NOT NULL DEFAULT 3 CHECK (credits >= 0),
    description TEXT NOT NULL DEFAULT ''
);

CREATE TABLE IF NOT EXISTS teachers (
    id      INTEGER PRIMARY KEY,
    name    TEXT NOT NULL UNIQUE
);

CREATE TABLE IF NOT EXISTS sections (
    id          INTEGER PRIMARY KEY,
    course_id   INTEGER NOT NULL REFERENCES courses(id) ON DELETE CASCADE,
    teacher_id  INTEGER NOT NULL REFERENCES teachers(id),
    capacity    INTEGER NOT NULL CHECK (capacity >= 0),
    -- Seats already granted. Maintained transactionally with the grant row, so
    -- it can never drift from COUNT(enrollments) -- see the invariant check in
    -- db.rs, which is run on every startup.
    taken       INTEGER NOT NULL DEFAULT 0 CHECK (taken >= 0),
    location    TEXT NOT NULL DEFAULT '',
    -- Meeting time. day: 0=Mon .. 6=Sun. Periods are 1-based slots within a day.
    day         INTEGER NOT NULL CHECK (day BETWEEN 0 AND 6),
    period_lo   INTEGER NOT NULL CHECK (period_lo >= 1),
    period_hi   INTEGER NOT NULL CHECK (period_hi >= period_lo),
    -- Week range and parity. odd=1/even=1/both=1 is enforced in code; storing
    -- three flags keeps the SQL readable and the mask computable.
    week_lo     INTEGER NOT NULL CHECK (week_lo >= 1),
    week_hi     INTEGER NOT NULL CHECK (week_hi <= 64 AND week_hi >= week_lo),
    weeks_odd   INTEGER NOT NULL DEFAULT 1 CHECK (weeks_odd IN (0,1)),
    weeks_even  INTEGER NOT NULL DEFAULT 1 CHECK (weeks_even IN (0,1)),
    -- Precomputed u64 week mask. This is the hot-path representation: the
    -- conflict check is a single AND. Kept in the row so no per-request
    -- computation is needed.
    week_mask   INTEGER NOT NULL DEFAULT 0,
    CHECK (weeks_odd = 1 OR weeks_even = 1),
    CHECK (taken <= capacity)
);

CREATE INDEX IF NOT EXISTS idx_sections_course ON sections(course_id);

-- ------------------------------------------------------------- the plan

-- Which sections a tag is expected/able to take.
--   kind = 'required'  -> compulsory; the student is auto-enrolled in one
--   kind = 'elective'  -> student picks up to `quota` of them
CREATE TABLE IF NOT EXISTS tag_plan (
    id          INTEGER PRIMARY KEY,
    tag_id      INTEGER NOT NULL REFERENCES tags(id) ON DELETE CASCADE,
    section_id  INTEGER NOT NULL REFERENCES sections(id) ON DELETE CASCADE,
    kind        TEXT NOT NULL CHECK (kind IN ('required', 'elective')),
    -- Only meaningful for electives: how many of this tag's electives a student
    -- must take. Stored per-row for simplicity; the effective quota is the max
    -- over the tag's elective rows.
    quota       INTEGER NOT NULL DEFAULT 0,
    -- Minimum GPA required to select this elective (0 = no restriction).
    min_gpa     REAL NOT NULL DEFAULT 0,
    UNIQUE (tag_id, section_id)
);

CREATE INDEX IF NOT EXISTS idx_plan_tag ON tag_plan(tag_id);
-- Effective elective quota is looked up on every enroll decision; a covering
-- index keeps that MAX(quota) query from scanning the tag's plan rows.
CREATE INDEX IF NOT EXISTS idx_plan_tag_kind_quota ON tag_plan(tag_id, kind, quota);

-- ---------------------------------------------------------- enrollments

CREATE TABLE IF NOT EXISTS enrollments (
    id          INTEGER PRIMARY KEY,
    student_id  INTEGER NOT NULL REFERENCES students(id) ON DELETE CASCADE,
    section_id  INTEGER NOT NULL REFERENCES sections(id) ON DELETE CASCADE,
    kind        TEXT NOT NULL CHECK (kind IN ('required', 'elective')),
    -- Request id for idempotency: a retried request must not consume a second
    -- seat. UNIQUE makes the retry a no-op at the database level.
    request_id  TEXT NOT NULL UNIQUE,
    created_at  TEXT NOT NULL DEFAULT (datetime('now')),
    -- A student may hold a given section at most once.
    UNIQUE (student_id, section_id)
);

CREATE INDEX IF NOT EXISTS idx_enroll_student ON enrollments(student_id);

-- Audit log of every decision, including rejections. Useful both for support
-- ("why was I refused?") and for verifying the no-oversell invariant after the
-- fact.
CREATE TABLE IF NOT EXISTS decisions (
    id          INTEGER PRIMARY KEY,
    student_id  INTEGER NOT NULL,
    section_id  INTEGER NOT NULL,
    outcome     TEXT NOT NULL,
    reason      TEXT NOT NULL DEFAULT '',
    at          TEXT NOT NULL DEFAULT (datetime('now'))
);

-- Durable log <-> SQLite apply watermark.
CREATE TABLE IF NOT EXISTS meta (
    key   TEXT PRIMARY KEY,
    value TEXT NOT NULL
);
