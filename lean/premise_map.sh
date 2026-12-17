#!/bin/sh
# Prints, for every theorem of Justify.lean that takes a premise as a hypothesis, the premises it takes: a
# hypothesis whose type mentions one of the definitions below that state a premise. premise_map.txt is its
# output; the Rust test results_name_the_premises_their_theorems_assume checks that every result of
# docs/premises.md citing such a theorem names those premises, and reproduce.sh that this script still
# prints premise_map.txt.
set -eu
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -r "$tmp"' EXIT
{ echo "import Lean"; cat Justify.lean; } > "$tmp/Map.lean"
cat >> "$tmp/Map.lean" <<'LEAN'

open Lean Meta in
#eval show MetaM Unit from do
  -- the definitions that state a premise, with the premise's names in premises.md (any one will do)
  let tags : List (Name × String) := [
    (``AE.SelfApplication, "the test"), (``AE.SelfApplicationCovered, "the test"),
    (``AE.FreshStart, "R12"), (``AE.FreshStartL, "R12"),
    (``AE.Openness, "the test|R13"), (``AE.OpennessBy, "R13"), (``AE.EndsByR5, "R5"),
    (``AE.Form.Publicity, "publicity")]
  let env ← getEnv
  let mut lines : Array String := #[]
  for (n, ci) in env.constants.toList do
    if !(`AE).isPrefixOf n then continue
    let .thmInfo t := ci | continue
    let ids ← forallTelescope t.type fun xs _ => do
      let mut s : Array String := #[]
      for x in xs do
        for c in (← inferType x).getUsedConstants do
          if let some (_, id) := tags.find? (·.1 == c) then
            if !s.contains id then s := s.push id
      return s
    if !ids.isEmpty then
      lines := lines.push s!"{n.components.getLast!} {", ".intercalate (ids.qsort (· < ·)).toList}"
  IO.println ("\n".intercalate (lines.qsort (· < ·)).toList)
LEAN
lean "$tmp/Map.lean"
