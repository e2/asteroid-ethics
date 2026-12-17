#!/bin/sh
# Prints, from Lean's executable model (AE.Exec.passesAll), whether each standard passes the
# self-application test with two robots at 1 to 4 rounds, one line a cell, in the form of
# `ae justify exec-table`. exec_table.txt is its output, which the Rust test
# rust_and_lean_agree_on_the_test compares with the Rust enumeration; reproduce.sh checks that this script
# still prints exec_table.txt.
set -eu
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -r "$tmp"' EXIT
cat Justify.lean > "$tmp/Table.lean"
cat >> "$tmp/Table.lean" <<'LEAN'

open AE.Exec in
#eval IO.println (String.intercalate "\n"
  ([answerability, later, all, neither, authority, actual, shared].flatMap fun st =>
    [1, 2, 3, 4].map fun n => s!"{st.name} {n} {if passesAll st 2 n then "passes" else "fails"}"))
LEAN
lean "$tmp/Table.lean"
