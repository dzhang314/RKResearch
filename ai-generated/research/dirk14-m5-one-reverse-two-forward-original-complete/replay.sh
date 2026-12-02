#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
case "${1:-all}" in standard|flint|all) mode="${1:-all}";;
  *) echo "usage: bash replay.sh [standard|flint|all]" >&2; exit 2;;
esac
python3 -B verify_inputs.py
while IFS=$'\t' read -r suite packet runner program; do
  [ "$suite" != suite ] || continue
  if [ "$mode" != all ] && [ "$mode" != "$suite" ]; then continue; fi
  printf '\n== %s / %s (%s) ==\n' "$packet" "$program" "$suite"
  (cd "../$packet"; if [ "$runner" = python ]; then python3 -Bu "$program"; else bash "$program"; fi)
done < RUNS.tsv
printf '\nOriginal M5 (1,2) restored exact replay: %s OK\n' "$mode"
