#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
test "$#" -le 1 && { test "$#" -eq 0 || test "$1" = direct; } || { echo 'usage: bash replay.sh [direct]' >&2; exit 2; }
export PYTHONDONTWRITEBYTECODE=1
python3 -B verify_inputs.py
python3 -B checks.py "$@"
