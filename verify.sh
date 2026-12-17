#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lake build
scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT
lake env lean Check.lean | tee "$scratch/axioms"
test "$(grep -Fc 'depends on axioms: [propext, Classical.choice, Quot.sound]' "$scratch/axioms")" -eq 7

# Negative controls. Compile copies so the working tree is never modified.
sed 's/fork.radius = 2/fork.radius = 1/' HarmonicRadius/Witness.lean > "$scratch/BadRadius.lean"
sed 's/60\*r + 4 ≤ p.h60/60*r + 5 ≤ p.h60/' HarmonicRadius/Profile.lean > "$scratch/BadGap.lean"
sed "s@1/15 ≤ gap@1/14 ≤ gap@" HarmonicRadius/Theorem.lean > "$scratch/BadTheorem.lean"
for file in "$scratch"/*.lean; do
  if lake env lean "$file" > "$file.log" 2>&1; then
    echo "Unexpected success for $file" >&2
    exit 1
  fi
  grep -Ei 'decide|omega|kernel|linarith' "$file.log" >/dev/null || { cat "$file.log"; exit 1; }
  echo "Rejected $(basename "$file") as expected"
done
