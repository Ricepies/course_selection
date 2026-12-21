#!/usr/bin/env bash
# run_tlc.sh -- run TLC on the TLA+ engine specification.
#
# Usage:
#   ./run_tlc.sh [SPEC.tla [CONFIG.cfg]]
#
# With no arguments, checks CourseSelect.tla with CourseSelect.cfg in this
# directory.  Explicit paths may be given; if CONFIG.cfg is omitted it is
# derived from SPEC.tla's basename (and must exist).  When running in the
# default mode, any additional *buggy*/*bad*/*negative*/*broken*/*control*
# *.cfg files next to the default spec are also run as negative controls and
# must produce a TLC violation/counterexample.
#
# Environment:
#   TLA2TOOLS_JAR   Path to a local tla2tools.jar (takes precedence).
#   TLC_TIMEOUT     Wall-clock timeout in seconds per TLC run (default: 120).
#   XDG_CACHE_HOME  Cache root; the jar is stored in $XDG_CACHE_HOME/tla2tools
#                   (default: ~/.cache/tla2tools/tla2tools.jar).
#   TLC_RUN_NEGATIVE  Set to 0 to skip negative-control configs (default: 1).
#
# Exit status is 0 only if the main check reports "No error has been found"
# (and every discovered negative control reports a genuine violation).
set -uo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"

TLA2TOOLS_VERSION="1.8.0"
JAR_URL="https://github.com/tlaplus/tlaplus/releases/download/v${TLA2TOOLS_VERSION}/tla2tools.jar"
API_ASSET_ID="888255022"
API_ASSET_URL="https://api.github.com/repos/tlaplus/tlaplus/releases/assets/${API_ASSET_ID}"
RELEASE_API_URL="https://api.github.com/repos/tlaplus/tlaplus/releases/tags/v${TLA2TOOLS_VERSION}"
KNOWN_JAR_SHA256="b6cd3c359d6b9f5ee8af6699fb8e0e87606cbbff644954fbe79fd8f4b68da6f7"

TLC_TIMEOUT="${TLC_TIMEOUT:-120}"
CACHE_DIR="${XDG_CACHE_HOME:-${HOME:-/tmp}/.cache}/tla2tools"
CACHE_JAR="$CACHE_DIR/tla2tools.jar"

WORKDIR=""
TEMP_JAR=""

cleanup() {
  [ -n "$WORKDIR" ] && rm -rf "$WORKDIR"
  [ -n "$TEMP_JAR" ] && rm -f "$TEMP_JAR"
}
trap cleanup EXIT INT TERM

die() {
  printf 'run_tlc.sh: ERROR: %s\n' "$*" >&2
  exit 1
}

warn() {
  printf 'run_tlc.sh: WARN: %s\n' "$*" >&2
}

# A usable tla2tools jar is a non-trivial zip archive containing tlc2/TLC.class.
is_valid_jar() {
  local f="$1" size listing
  [ -f "$f" ] && [ -r "$f" ] || return 1
  size=$(wc -c < "$f" 2>/dev/null || printf '0')
  [ "${size:-0}" -ge 100000 ] || return 1
  if command -v unzip >/dev/null 2>&1; then
    unzip -tqq "$f" >/dev/null 2>&1 || return 1
    listing=$(unzip -l "$f" 2>/dev/null) || return 1
    grep -q ' tlc2/TLC\.class' <<< "$listing" || return 1
  elif command -v python3 >/dev/null 2>&1; then
    python3 -I - "$f" >/dev/null 2>&1 <<'PY' || return 1
import sys, zipfile
with zipfile.ZipFile(sys.argv[1]) as z:
    if z.testzip() is not None:
        sys.exit(1)
    if 'tlc2/TLC.class' not in z.namelist():
        sys.exit(1)
PY
  else
    # Last-resort check: zip magic bytes plus plausible size.
    [ "$(head -c 2 "$f" 2>/dev/null)" = "PK" ] || return 1
  fi
  return 0
}

check_downloaded_jar() {
  local f="$1"
  is_valid_jar "$f" || return 1
  if command -v sha256sum >/dev/null 2>&1; then
    local got
    got=$(sha256sum "$f" 2>/dev/null | awk '{print $1}')
    if [ -n "$got" ] && [ "$got" != "$KNOWN_JAR_SHA256" ]; then
      warn "downloaded tla2tools.jar has unexpected SHA-256: $got"
      return 1
    fi
  fi
  return 0
}

# Fetch a jar into $1.  Tries the direct release URL first with short
# timeouts, then the GitHub API asset endpoint (pinned id and release-metadata
# lookup).  Returns nonzero if no valid download could be obtained.
try_download() {
  local out="$1" meta dl

  rm -f "$out"
  if command -v curl >/dev/null 2>&1; then
    # 1. Direct release download.
    if curl -fsSL --connect-timeout 5 --max-time 45 "$JAR_URL" -o "$out" 2>/dev/null \
        && check_downloaded_jar "$out"; then
      return 0
    fi
    rm -f "$out"

    # 2. GitHub API asset id (v1.8.0 tla2tools.jar), octet-stream redirect.
    if curl -fsSL --connect-timeout 5 --max-time 45 \
        -H 'Accept: application/octet-stream' "$API_ASSET_URL" -o "$out" 2>/dev/null \
        && check_downloaded_jar "$out"; then
      return 0
    fi
    rm -f "$out"

    # 3. Look up the asset URL in the release metadata and download that.
    meta=$(curl -fsSL --connect-timeout 5 --max-time 20 \
      -H 'Accept: application/vnd.github+json' "$RELEASE_API_URL" 2>/dev/null) || meta=""
    if [ -n "$meta" ]; then
      if command -v python3 >/dev/null 2>&1; then
        dl=$(printf '%s' "$meta" | python3 -I -c 'import json, sys
try:
    data = json.load(sys.stdin)
except Exception:
    sys.exit(0)
for asset in data.get("assets", []):
    if asset.get("name") == "tla2tools.jar":
        print(asset.get("browser_download_url", ""))
        break' 2>/dev/null)
      else
        dl=$(printf '%s\n' "$meta" \
          | grep -oE 'https://[^"]*/tla2tools\.jar' | sed -n '1p')
      fi
      if [ -n "$dl" ] \
          && curl -fsSL --connect-timeout 5 --max-time 45 "$dl" -o "$out" 2>/dev/null \
          && check_downloaded_jar "$out"; then
        return 0
      fi
      rm -f "$out"
    fi
  fi

  if command -v wget >/dev/null 2>&1; then
    if wget -q --timeout=5 --tries=1 -O "$out" "$JAR_URL" 2>/dev/null \
        && check_downloaded_jar "$out"; then
      return 0
    fi
    rm -f "$out"
    if wget -q --timeout=5 --tries=1 --header='Accept: application/octet-stream' \
        -O "$out" "$API_ASSET_URL" 2>/dev/null \
        && check_downloaded_jar "$out"; then
      return 0
    fi
    rm -f "$out"
  fi

  if command -v python3 >/dev/null 2>&1; then
    if python3 -I -c '
import sys, urllib.request
req = urllib.request.Request(sys.argv[1], headers={"User-Agent": "tla2tools-fetch"})
with urllib.request.urlopen(req, timeout=10) as r, open(sys.argv[2], "wb") as f:
    while True:
        chunk = r.read(65536)
        if not chunk:
            break
        f.write(chunk)
' "$JAR_URL" "$out" >/dev/null 2>&1 && check_downloaded_jar "$out"; then
      return 0
    fi
    rm -f "$out"
    if python3 -I -c '
import sys, urllib.request
req = urllib.request.Request(sys.argv[1], headers={
    "User-Agent": "tla2tools-fetch",
    "Accept": "application/octet-stream",
})
with urllib.request.urlopen(req, timeout=20) as r, open(sys.argv[2], "wb") as f:
    while True:
        chunk = r.read(65536)
        if not chunk:
            break
        f.write(chunk)
' "$API_ASSET_URL" "$out" >/dev/null 2>&1 && check_downloaded_jar "$out"; then
      return 0
    fi
    rm -f "$out"
  fi

  return 1
}

locate_jar() {
  local jar=""

  if [ -n "${TLA2TOOLS_JAR:-}" ]; then
    jar="$TLA2TOOLS_JAR"
    [ -f "$jar" ] || die "TLA2TOOLS_JAR is set but does not exist: $jar"
    is_valid_jar "$jar" || die "TLA2TOOLS_JAR is not a valid tla2tools.jar: $jar"
    printf '%s\n' "$jar"
    return 0
  fi

  for candidate in "$SCRIPT_DIR/tla2tools.jar" "$CACHE_JAR"; do
    if [ -f "$candidate" ]; then
      if is_valid_jar "$candidate"; then
        printf '%s\n' "$candidate"
        return 0
      fi
      warn "ignoring invalid cached jar: $candidate"
    fi
  done

  command -v java >/dev/null 2>&1 || die "java not found on PATH; install a JRE/JDK (Java 11+) to run TLC"

  local tmp
  if mkdir -p "$CACHE_DIR" 2>/dev/null && [ -w "$CACHE_DIR" ]; then
    tmp=$(mktemp "$CACHE_DIR/.tla2tools.XXXXXX") || tmp=""
  else
    warn "cannot write cache dir $CACHE_DIR; downloading to a temporary location"
    tmp=$(mktemp "${TMPDIR:-/tmp}/tla2tools.XXXXXX") || tmp=""
  fi
  [ -n "$tmp" ] || die "could not create a temporary file for tla2tools.jar"

  printf 'run_tlc.sh: tla2tools.jar not found; downloading v%s...\n' "$TLA2TOOLS_VERSION" >&2
  if ! try_download "$tmp"; then
    rm -f "$tmp"
    die "could not download tla2tools.jar (direct URL and GitHub API both failed). Install it manually and set TLA2TOOLS_JAR=/path/to/tla2tools.jar"
  fi

  if [ "$(dirname "$tmp")" = "$CACHE_DIR" ] 2>/dev/null; then
    mv -f "$tmp" "$CACHE_JAR" || die "failed to install jar at $CACHE_JAR"
    jar="$CACHE_JAR"
  else
    jar="$tmp"
    TEMP_JAR="$tmp"
  fi
  printf 'run_tlc.sh: using tla2tools.jar at %s\n' "$jar" >&2
  printf '%s\n' "$jar"
}

command -v java >/dev/null 2>&1 || die "java not found on PATH; install a JRE/JDK (Java 11+) to run TLC"
command -v timeout >/dev/null 2>&1 || die "timeout (coreutils) not found on PATH"

if [ "$#" -gt 2 ]; then
  die "usage: $0 [SPEC.tla [CONFIG.cfg]]"
fi

# Resolve CLI arguments before doing any network work.
DEFAULT_MODE=0
if [ "$#" -eq 0 ]; then
  DEFAULT_MODE=1
  SPEC="$SCRIPT_DIR/CourseSelect.tla"
  CFG="$SCRIPT_DIR/CourseSelect.cfg"
else
  SPEC="$1"
  if [ "$#" -eq 2 ]; then
    CFG="$2"
  else
    CFG="${SPEC%.tla}.cfg"
  fi
  [ -f "$SPEC" ] || die "spec file not found: $SPEC"
  [ -f "$CFG" ] || die "config file not found: $CFG"
fi
[ -f "$SPEC" ] || die "spec file not found: $SPEC"
[ -f "$CFG" ] || die "config file not found: $CFG"

JAR="$(locate_jar)" || exit 1

SPEC_DIR="$(cd "$(dirname "$SPEC")" && pwd)"
SPEC_NAME="$(basename "$SPEC")"
CFG_NAME="$(basename "$CFG")"

WORKDIR="$(mktemp -d "${TMPDIR:-/tmp}/tlc-run.XXXXXX")" || die "could not create temp dir"
# Copy all local specs/configs so the run happens entirely outside the repo and
# TLC's states/ output cannot pollute the working tree.
shopt -s nullglob
for f in "$SPEC_DIR"/*.tla "$SPEC_DIR"/*.cfg; do
  cp "$f" "$WORKDIR/" || die "failed to copy $f into temp workdir"
done
shopt -u nullglob

run_tlc_one() {
  # $1 = spec basename, $2 = cfg basename, $3 = expected: ok | violation
  local spec_name="$1" cfg_name="$2" expected="$3"
  local log rc timed_out=0
  log="$WORKDIR/tlc-$spec_name-$cfg_name.log"

  printf -- '--- TLC: %s + %s (expected: %s, timeout: %ss) ---\n' \
    "$spec_name" "$cfg_name" "$expected" "$TLC_TIMEOUT"
  ( cd "$WORKDIR" && timeout -k 5 "$TLC_TIMEOUT" java -cp "$JAR" tlc2.TLC \
      -config "$cfg_name" "$spec_name" ) >"$log" 2>&1
  rc=$?

  if [ "$rc" -eq 124 ] || [ "$rc" -eq 137 ]; then
    timed_out=1
  fi

  cat "$log"

  if [ "$timed_out" -eq 1 ]; then
    printf 'TLC TIMEOUT after %ss for %s + %s\n' "$TLC_TIMEOUT" "$spec_name" "$cfg_name"
    return 124
  fi

  if [ "$expected" = "ok" ]; then
    if [ "$rc" -eq 0 ] && grep -q 'No error has been found' "$log"; then
      printf 'TLC OK: %s + %s\n' "$spec_name" "$cfg_name"
      return 0
    fi
    printf 'TLC FAILED (exit %s): %s + %s did not report "No error has been found"\n' \
      "$rc" "$spec_name" "$cfg_name"
    return 1
  fi

  # Negative control: must terminate with a real invariant/temporal/deadlock
  # violation, not a parse/configuration error.
  if [ "$rc" -ne 0 ] && grep -Eq 'Error:.*(violated|reached|failed)|Deadlock reached' "$log"; then
    printf 'TLC negative control OK: %s + %s produced a violation (exit %s)\n' \
      "$spec_name" "$cfg_name" "$rc"
    return 0
  fi
  printf 'TLC negative control FAILED: %s + %s did not produce the expected violation (exit %s)\n' \
    "$spec_name" "$cfg_name" "$rc"
  return 1
}

MAIN_RC=0
run_tlc_one "$SPEC_NAME" "$CFG_NAME" ok || MAIN_RC=$?

NEG_RC=0
if [ "$DEFAULT_MODE" -eq 1 ] && [ "${TLC_RUN_NEGATIVE:-1}" != "0" ]; then
  shopt -s nullglob
  for neg_cfg in "$SPEC_DIR"/*.cfg; do
    neg_base="$(basename "$neg_cfg")"
    [ "$neg_base" = "$CFG_NAME" ] && continue
    neg_lower="$(printf '%s' "$neg_base" | tr '[:upper:]' '[:lower:]')"
    case "$neg_lower" in
      *buggy*.cfg|*bad*.cfg|*negative*.cfg|*broken*.cfg|*control*.cfg) ;;
      *) continue ;;
    esac
    neg_spec="$SPEC_DIR/${neg_base%.cfg}.tla"
    if [ -f "$neg_spec" ]; then
      neg_spec_name="$(basename "$neg_spec")"
    else
      neg_spec_name="$SPEC_NAME"
    fi
    if ! run_tlc_one "$neg_spec_name" "$neg_base" violation; then
      NEG_RC=1
    fi
  done
  shopt -u nullglob
fi

if [ "$MAIN_RC" -eq 0 ] && [ "$NEG_RC" -eq 0 ]; then
  exit 0
fi
exit 1
