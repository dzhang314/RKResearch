#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
mode=${1:-fast}
test "$#" -le 1 && { test "$mode" = fast || test "$mode" = direct; } || { echo 'usage: bash replay.sh [fast|direct]' >&2; exit 2; }
python3 verify_inputs.py
python3 verify_floor.py
python3 ledger.py "$mode"
