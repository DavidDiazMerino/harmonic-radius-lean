#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
printf 'order total max_degree_below_three strict equality\n'
for n in $(seq 1 "${1:-13}"); do
  printf '%s ' "$n"
  "${GENG:-nauty-geng}" -q -c -D3 "$n" | python3 check.py
done
