#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 -B replay.py
output=$("${SINGULAR:-Singular}" -q replay.sing 2>&1)
printf '%s\n' "$output"
grep -Fxq 'exact characteristic-zero gcd PASS' <<<"$output"
if grep -Eq '^[[:space:]]*\?' <<<"$output"; then exit 1; fi
