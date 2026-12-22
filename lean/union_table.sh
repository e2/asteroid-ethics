#!/bin/sh
# Prints, from Lean's combined model (AE.Union, premises.md #117), whom each event wrongs after every short
# history of two robots and two places: one line for each history of up to two events, from the start and after
# an opening in which A takes place 0 and B twice uses it wrongly, with one character for each possible next
# event (`_` nobody, `A`, `B`). union_table.txt is its output, which the Rust test
# rust_and_lean_agree_on_the_combined_model compares with an implementation of its own (rust/src/wrongs.rs);
# reproduce.sh checks that this script still prints union_table.txt.
set -eu
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -r "$tmp"' EXIT
cat Justify.lean > "$tmp/Table.lean"
cat >> "$tmp/Table.lean" <<'LEAN'

namespace UnionTable
open AE.Union

abbrev E := AE.Union.Ev Bool Bool

def rs : List Bool := [true, false]
def ps : List Bool := [false, true]
def who : Bool → String
  | true => "A"
  | false => "B"
def pl : Bool → String
  | false => "0"
  | true => "1"

def evs : List (String × E) :=
  (rs.flatMap fun x => ps.flatMap fun p => [("u" ++ who x ++ pl p, .use x p), ("m" ++ who x ++ pl p, .meantime x p true), ("n" ++ who x ++ pl p, .meantime x p false),
    ("a" ++ who x ++ pl p, .answer x p), ("l" ++ who x ++ pl p, .leave x p)]) ++ [("sAB", .stop true false), ("sBA", .stop false true)]

def verdict (h : List E) (e : E) : String := match wrongs (st h) e with
  | none => "_"
  | some x => who x

/-- Every sequence of `n` events, oldest first, in lexicographic order. -/
def seqs : Nat → List (List (String × E))
  | 0 => [[]]
  | n + 1 => (seqs n).flatMap fun s => evs.map fun e => s ++ [e]

def opening : List (String × E) := [("uA0", .use true false), ("uB0", .use false false), ("uB0", .use false false)]

end UnionTable

open UnionTable in
#eval IO.println (String.intercalate "\n"
  ([[], opening].flatMap fun o => [0, 1, 2].flatMap fun n => (seqs n).map fun s =>
    let h := ((o ++ s).map (·.2)).reverse
    String.intercalate " " ((o ++ s).map (·.1)) ++ ": " ++ String.join (evs.map fun e => verdict h e.2)))
LEAN
lean "$tmp/Table.lean"
