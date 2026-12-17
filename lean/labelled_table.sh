#!/bin/sh
# Prints, from Lean's labelled title (AE.rE, AE.holdE), the holder and the entitled robot after every
# possible sequence of labelled events of two robots, 1 to 3 events long, one line a sequence, in the form
# of `ae justify labelled-table`. labelled_table.txt is its output, which the Rust test
# rust_and_lean_agree_on_transfers compares with Rust's own title function; reproduce.sh checks that this
# script still prints labelled_table.txt.
set -eu
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -r "$tmp"' EXIT
cat Justify.lean > "$tmp/Table.lean"
cat >> "$tmp/Table.lean" <<'LEAN'

namespace LabelledTable
open AE

def evs : List (Ev Bool) :=
  [.keep, .takeUp true, .takeUp false, .release, .deliver true, .deliver false, .seize true, .seize false]

def who : Bool → String
  | true => "A"
  | false => "B"

def nameE : Ev Bool → String
  | .keep => "k"
  | .takeUp x => "t" ++ who x
  | .release => "r"
  | .deliver y => "d" ++ who y
  | .seize y => "s" ++ who y

def showH : Holder Bool → String
  | none => "_"
  | some x => who x

/-- `ValidE` as a Boolean, newest event first. -/
def validB : List (Ev Bool) → Bool
  | [] => true
  | .keep :: es => validB es
  | .takeUp _ :: es => validB es && holdE es == none
  | .release :: es => validB es && holdE es != none
  | .deliver y :: es => validB es && holdE es != none && holdE es != some y
  | .seize y :: es => validB es && holdE es != none && holdE es != some y

/-- Every sequence of `n` events, oldest first, in lexicographic order. -/
def seqs : Nat → List (List (Ev Bool))
  | 0 => [[]]
  | n + 1 => (seqs n).flatMap fun s => evs.map fun e => s ++ [e]

end LabelledTable

open AE LabelledTable in
#eval IO.println (String.intercalate "\n"
  ([1, 2, 3].flatMap fun n => (seqs n).filterMap fun s =>
    if validB s.reverse then
      some s!"{String.intercalate " " (s.map nameE)} holder {showH (holdE s.reverse)} title {showH (rE s.reverse)}"
    else none))
LEAN
lean "$tmp/Table.lean"
