#!/usr/bin/env bash
set -euo pipefail
export PYTHONDONTWRITEBYTECODE=1
here="$(cd "$(dirname "$0")" && pwd)"
verifier="${RK_PIN_VERIFIER:-$here/../../tools/verify-inputs-v1.py}"
python3 "$verifier" "$here"
tmp="$(mktemp -d)"
trap 'rm -rf -- "$tmp"' EXIT
"${CXX:-c++}" -std=c++17 -O3 "$here/rank.cpp" -o "$tmp/rank"
python3 "$here/checks.py" "${1:-standard}" "$tmp/minors.txt" "$tmp/rank"
