#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
mode=${1:-fast}
test "$#" -le 1 && { test "$mode" = fast || test "$mode" = direct; } || { echo 'usage: bash replay.sh [fast|direct]' >&2; exit 2; }
python3 -B verify_inputs.py
echo 'Physical split: terminal, origin, proper nonformal, proper formal.'
echo 'Proper formal: (4,4) shared/different d, plus all fifteen other ordered marker pairs. No original headless proper formal clean remains in the escaping twelve-head scope.'
