#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT
"${CXX:-g++}" -std=c++17 -Wall -Wextra -O3 degree4.cpp -o "$scratch/check"
echo "order checked minimum_gap minimizers graph6"
for n in $(seq 5 "${1:-12}"); do
  "${GENG:-nauty-geng}" -cq -D4 "$n" | "$scratch/check"
done
