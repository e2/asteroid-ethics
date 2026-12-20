#!/bin/sh
# Lists the axioms every theorem in Justify.lean depends on, as Lean's kernel reports them
# (`#print axioms`), with a count for each set. Expected: only Lean's standard axioms (propext,
# Classical.choice, Quot.sound), no `sorryAx` and no `Lean.ofReduceBool` (native_decide).
set -eu
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -r "$tmp"' EXIT
awk '
  { print }
  /^namespace / { ns[++d] = $2 }
  /^end / && d > 0 && $2 == ns[d] { d-- }
  match($0, /^(private )?theorem [^ ]+/) {
    split(substr($0, RSTART, RLENGTH), w, " "); n = w[length(w)]
    p = ""; for (i = 1; i <= d; i++) p = p ns[i] "."
    names[++k] = p n
  }
  END { print ""; for (i = 1; i <= k; i++) print "#print axioms " names[i] }
' Justify.lean > "$tmp/Axioms.lean"
lean "$tmp/Axioms.lean" > "$tmp/out.txt"
echo "theorems: $(grep -c 'axioms' "$tmp/out.txt")"
sed -e 's/.*depends on axioms: //' -e 's/.*does not depend on any axioms/(none)/' "$tmp/out.txt" | sort | uniq -c
# every theorem must be reported on, and every axiom named must be one of the three
if [ "$(grep -c '^#print axioms' "$tmp/Axioms.lean")" != "$(grep -c 'axioms' "$tmp/out.txt")" ]; then echo "some theorems weren't reported on" >&2; exit 1; fi
tr '\n' ' ' < "$tmp/out.txt" | grep -o 'axioms: \[[^]]*\]' | sed 's/^axioms: \[//; s/\]$//' | tr ',' '\n' | tr -d ' ' | sort -u > "$tmp/used.txt"
if grep -vx 'propext\|Classical\.choice\|Quot\.sound' "$tmp/used.txt" >&2; then echo "non-standard axiom found" >&2; exit 1; fi
