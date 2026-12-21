# ---- build stage ----
FROM rust:1-slim-bookworm AS builder

WORKDIR /src

# Build the server binary against the locked dependency graph.
COPY Cargo.toml Cargo.lock ./
COPY src ./src
COPY static ./static
RUN cargo build --release --locked --bin course-select

# ---- runtime stage ----
FROM debian:bookworm-slim

RUN groupadd --system app && useradd --system --gid app --home-dir /app app \
    && mkdir -p /app /data \
    && chown app:app /data

WORKDIR /app

COPY --from=builder /src/target/release/course-select /usr/local/bin/course-select
COPY --from=builder /src/static /app/static

ENV ADDR=0.0.0.0:8080 \
    DB_PATH=/data/course_select.db \
    STATIC_DIR=/app/static

USER app

EXPOSE 8080

CMD ["course-select"]
