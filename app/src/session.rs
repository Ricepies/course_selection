//! Session handling.
//!
//! Cookie-based sessions held in memory. A session is an opaque random token
//! mapped to a user id. In-memory is the right call here: sessions are cheap,
//! and losing them on restart only means students log in again. Persisting
//! sessions to the same SQLite file would put a write on every request, which
//! is exactly the coupling this design avoids elsewhere.

use rand::RngCore;
use std::collections::HashMap;
use std::sync::Mutex;

#[derive(Clone, Debug)]
pub struct Session {
    pub user_id: i64,
    pub username: String,
    pub display_name: String,
    pub role: String,
    /// For students, the `students.id`. None for admins.
    pub student_id: Option<i64>,
}

struct SessionState {
    /// The session itself.
    session: Session,
    /// A one-shot message to show on the next page render for this session.
    /// Stored per-session (not thread-local) because the POST handler that sets
    /// it and the GET handler that renders it are not guaranteed to run on the
    /// same worker thread. A thread-local flash is silently lost under a
    /// multi-threaded runtime -- which is exactly the bug this replaced.
    flash: Option<(String, String)>,
    /// Latest durable log sequence number written by this session (for
    /// read-your-own-writes without forcing a global applier flush).
    last_write_seq: u64,
}

const SESSION_SHARDS: usize = 64;

pub struct Sessions {
    shards: Box<[Mutex<HashMap<String, SessionState>>]>,
}

impl Default for Sessions {
    fn default() -> Self {
        Self::new()
    }
}

impl Sessions {
    pub fn new() -> Self {
        let shards = (0..SESSION_SHARDS)
            .map(|_| Mutex::new(HashMap::new()))
            .collect::<Vec<_>>()
            .into_boxed_slice();
        Self { shards }
    }

    #[inline]
    fn shard_for(&self, token: &str) -> &Mutex<HashMap<String, SessionState>> {
        let b = token.as_bytes();
        let h = if b.len() >= 2 {
            ((b[0] as usize) << 4) ^ (b[1] as usize)
        } else {
            b.first().copied().unwrap_or(0) as usize
        };
        &self.shards[h & (SESSION_SHARDS - 1)]
    }

    /// Create a session and return its token.
    pub fn create(&self, s: Session) -> String {
        let mut bytes = [0u8; 32];
        rand::thread_rng().fill_bytes(&mut bytes);
        let token = bytes.iter().map(|b| format!("{:02x}", b)).collect::<String>();
        self.shard_for(&token).lock().unwrap().insert(
            token.clone(),
            SessionState { session: s, flash: None, last_write_seq: 0 },
        );
        token
    }

    #[inline]
    pub fn get(&self, token: &str) -> Option<Session> {
        self.shard_for(token).lock().unwrap().get(token).map(|s| s.session.clone())
    }

    /// Resolve a session token to its student id without cloning session fields.
    /// Outer None = no such session; inner None = non-student session.
    #[inline]
    pub fn student_id_for_token(&self, token: &str) -> Option<Option<i64>> {
        self.shard_for(token)
            .lock()
            .unwrap()
            .get(token)
            .map(|s| s.session.student_id)
    }

    pub fn remove(&self, token: &str) {
        self.shard_for(token).lock().unwrap().remove(token);
    }

    /// Queue a one-shot message for the next page rendered for this session.
    pub fn set_flash(&self, token: &str, kind: &str, msg: String) {
        if let Some(st) = self.shard_for(token).lock().unwrap().get_mut(token) {
            st.flash = Some((kind.to_string(), msg));
        }
    }

    /// Take the pending flash, if any. One-shot: cleared on read.
    pub fn take_flash(&self, token: &str) -> Option<(String, String)> {
        self.shard_for(token)
            .lock()
            .unwrap()
            .get_mut(token)
            .and_then(|st| st.flash.take())
    }

    pub fn set_last_write_seq(&self, token: &str, seq: u64) {
        if let Some(st) = self.shard_for(token).lock().unwrap().get_mut(token) {
            if seq > st.last_write_seq {
                st.last_write_seq = seq;
            }
        }
    }

    pub fn last_write_seq(&self, token: &str) -> u64 {
        self.shard_for(token)
            .lock()
            .unwrap()
            .get(token)
            .map(|st| st.last_write_seq)
            .unwrap_or(0)
    }
}

/// Borrow the session token out of a Cookie header without allocating.
#[inline]
pub fn session_cookie_str(headers: &axum::http::HeaderMap) -> Option<&str> {
    let raw = headers.get(axum::http::header::COOKIE)?.to_str().ok()?;
    for part in raw.split(';') {
        let part = part.trim();
        if let Some(rest) = part.strip_prefix("sid=") {
            return Some(rest);
        }
    }
    None
}

/// Read the session cookie out of a Cookie header.
pub fn session_cookie(headers: &axum::http::HeaderMap) -> Option<String> {
    let raw = headers.get(axum::http::header::COOKIE)?.to_str().ok()?;
    for part in raw.split(';') {
        let part = part.trim();
        if let Some(rest) = part.strip_prefix("sid=") {
            return Some(rest.to_string());
        }
    }
    None
}

pub fn set_cookie(token: &str) -> String {
    // HttpOnly so script cannot read it; SameSite=Lax so a cross-site form post
    // cannot ride the session; Path=/ so it applies everywhere.
    format!("sid={token}; HttpOnly; SameSite=Lax; Path=/; Max-Age=86400")
}

pub fn clear_cookie() -> String {
    "sid=; HttpOnly; SameSite=Lax; Path=/; Max-Age=0".to_string()
}
