#!/usr/bin/env bash
# Fetch only the transitive dependencies used by these proofs.
set -euo pipefail
cd "$(dirname "$0")"
lake exe cache get Mathlib.Combinatorics.SimpleGraph.Diam \
  Mathlib.Combinatorics.SimpleGraph.DegreeSum Mathlib.Combinatorics.SimpleGraph.Acyclic \
  Mathlib.Tactic.Linarith Mathlib.Tactic.NormNum
