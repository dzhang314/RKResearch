#!/usr/bin/env bash
set -euo pipefail
export PYTHONDONTWRITEBYTECODE=1
cd "$(dirname "$0")"
mode=fast
if test "$#" -eq 1; then mode="$1"; fi
test "$#" -le 1 && { test "$mode" = fast || test "$mode" = direct; } || { echo 'usage: bash replay.sh [fast|direct]' >&2; exit 2; }
python3 verify_inputs.py
printf '%s\n' 'Proper nonzero unheaded clock: zero-eigenvalue or exact marked-pole exclusion.' 'Unit unheaded clock: original preterminal indicator and global e charge contradiction.' 'Origin or headed carrier remains outside this join.'
