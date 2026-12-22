//! Course selection server.

use std::sync::Arc;

use course_select::durable::DurableStore;
use course_select::{db, routes, seed, session, views};
use tracing_subscriber::EnvFilter;

#[tokio::main]
async fn main() {
    tracing_subscriber::fmt()
        .with_env_filter(EnvFilter::try_from_default_env().unwrap_or_else(|_| "info".into()))
        .init();

    let db_path = std::env::var("DB_PATH").unwrap_or_else(|_| "course_select.db".into());
    let addr = std::env::var("ADDR").unwrap_or_else(|_| "127.0.0.1:8080".into());

    let database = db::open(&db_path).expect("open database");

    // Seed demo data on first run so the app is immediately explorable.
    {
        let mut conn = database.lock().unwrap();
        if let Err(e) = seed::seed(&mut conn) {
            eprintln!("seed failed: {e}");
        }
        // Startup invariant check: the cached seat counts must agree with the
        // enrollment rows. If they ever diverge, that is a bug worth knowing
        // about before students do.
        match db::check_invariant(&conn) {
            Ok(bad) if !bad.is_empty() => {
                eprintln!("WARNING: seat-count invariant violated for sections: {bad:?}");
            }
            Ok(_) => tracing::info!("seat-count invariant holds"),
            Err(e) => eprintln!("invariant check failed: {e}"),
        }
    }

    let read_pool_size: usize = std::env::var("READ_POOL_SIZE")
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or(16);
    let readers = db::ReadPool::open(&db_path, read_pool_size, database.clone())
        .expect("open read pool");

    let auth_concurrency: usize = std::env::var("AUTH_CONCURRENCY")
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or(8);

    let log_path = std::env::var("LOG_PATH").unwrap_or_else(|_| format!("{db_path}.fastlog"));
    let durable = Arc::new(
        DurableStore::open(&db_path, &log_path, &database).expect("open durable store"),
    );

    let state = Arc::new(routes::AppState {
        db: database,
        readers,
        durable,
        catalog_cache: Arc::new(course_select::cache::CatalogCache::new()),
        sessions: session::Sessions::new(),
        auth_permits: Arc::new(tokio::sync::Semaphore::new(auth_concurrency)),
        engine_gate: Arc::new(tokio::sync::RwLock::new(())),
    });

    let static_dir = std::env::var("STATIC_DIR").unwrap_or_else(|_| "static".into());
    let serve = tower_http::services::ServeDir::new(&static_dir);

    let app = routes::router(state)
        .nest_service("/static", serve)
        .fallback(not_found);

    tracing::info!("listening on http://{addr}");
    let listen_addr: std::net::SocketAddr = addr.parse().expect("invalid ADDR (expected host:port)");
    let listener = routes::bind_listener(listen_addr, 4096).expect("bind");
    axum::serve(listener, app).await.expect("serve");
}

async fn not_found() -> impl axum::response::IntoResponse {
    let body = views::shell(
        "Not found",
        None,
        maud::html! {
            div .page-head { h1 .headline { "Not found" } }
            p .muted { "That page does not exist. " a href="/" { "Go home" } }
        },
    );
    (axum::http::StatusCode::NOT_FOUND, axum::response::Html(body.into_string()))
}
