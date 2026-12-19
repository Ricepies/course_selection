#!/bin/sh
# Run the four bounded model checks and print the raw Z3 output.
# Expected results are stated in each file's header; they are:
#   alloc_safe    sat, unsat, unsat, unsat, sat
#   alloc_buggy   sat, sat, unsat, sat, sat
#   overlap_sym   unsat, sat, sat, unsat, sat
#   double_book   sat, sat, unsat, unsat, unsat, unsat, sat, sat
#
# Regenerate the .smt2 files from gen_bmc.py if they are ever edited.
set -e
cd "$(dirname "$0")"
for f in alloc_safe alloc_buggy overlap_sym double_book; do
    echo "########## $f.smt2 ##########"
    z3 -smt2 "$f.smt2"
    echo
done
