#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
test "$#" -eq 0 || { echo 'usage: bash replay.sh' >&2; exit 2; }
python3 verify_inputs.py
python3 exact_guards.py
