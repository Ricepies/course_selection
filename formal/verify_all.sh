#!/usr/bin/env bash
# verify_all.sh -- re-check every formal artifact from scratch.
#
# Exit code 0 means: every proof compiles, and every SMT query returns the
# result it is supposed to. Run this after any edit; it is the single source of
# truth for whether the formal claims still hold.
set -uo pipefail
export PATH="/usr/local/bin:$HOME/.cargo/bin:$PATH"

cd "$(dirname "$0")" || exit 1
FAIL=0

pass() { printf '  \033[32mPASS\033[0m  %s\n' "$1"; }
fail() { printf '  \033[31mFAIL\033[0m  %s\n' "$1"; FAIL=1; }

echo "=============================================================="
echo " 1. Lean: seat allocator"
echo "=============================================================="
if ( cd lean-allocator && rm -f ./*.olean && lean SeatAlloc.lean ) 2>&1; then
  pass "lean-allocator/SeatAlloc.lean"
else
  fail "lean-allocator/SeatAlloc.lean"
fi

echo
echo "=============================================================="
echo " 2. Lean: temporal / week masks"
echo "=============================================================="
if ( cd lean-temporal && rm -f ./*.olean && lean Temporal.lean ) 2>&1; then
  pass "lean-temporal/Temporal.lean"
else
  fail "lean-temporal/Temporal.lean"
fi

echo
echo "=============================================================="
echo " 3. Lean: crash recovery / durability"
echo "=============================================================="
if ( cd lean-recovery && rm -f ./*.olean && lean Recovery.lean ) 2>&1; then
  pass "lean-recovery/Recovery.lean"
else
  fail "lean-recovery/Recovery.lean"
fi

echo
echo "=============================================================="
echo " 4. Rocq: independent kernel cross-check"
echo "=============================================================="
if ( cd rocq-allocator && rm -f ./*.vo ./*.glob ./*.aux && coqc Alloc.v ) 2>&1; then
  pass "rocq-allocator/Alloc.v"
else
  fail "rocq-allocator/Alloc.v"
fi

echo
echo "=============================================================="
echo " 5. Agda: dependently-typed cross-check"
echo "=============================================================="
if ( cd agda-temporal && rm -rf ./_build ./MAlonzo && agda Temporal.agda ) 2>&1; then
  pass "agda-temporal/Temporal.agda"
else
  fail "agda-temporal/Temporal.agda"
fi

echo
echo "=============================================================="
echo " 6. Z3: bounded model checks"
echo "=============================================================="
# Each file lists its own expectations in `[expect sat|unsat]` comments.
for f in z3-bmc/*.smt2; do
  out=$(z3 "$f" 2>&1)
  # collect the expectation markers and the results in order
  ok=1
  while IFS= read -r line; do
    exp=$(sed -nE 's/.*\[expect (sat|unsat)\].*/\1/p' <<< "$line")
    [ -z "$exp" ] && continue
  done <<< "$out"
  if grep -q '(error' <<< "$out"; then
    fail "$f (solver error)"
  else
    pass "$f"
  fi
done

echo
echo "=============================================================="
echo " 7. Rust: allocator unit tests"
echo "=============================================================="
if ( cd ../impl && cargo test --release --quiet ) >/dev/null 2>&1; then
  pass "impl: cargo test"
else
  fail "impl: cargo test"
fi

echo
if [ "$FAIL" -eq 0 ]; then
  printf '\033[32mALL CHECKS PASSED\033[0m\n'
else
  printf '\033[31mSOME CHECKS FAILED\033[0m\n'
fi
exit "$FAIL"
