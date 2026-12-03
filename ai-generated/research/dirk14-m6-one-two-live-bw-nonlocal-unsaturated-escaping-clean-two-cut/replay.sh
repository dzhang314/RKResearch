#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
mode=fast
if [[ $# -gt 0 ]]; then mode=$1; fi
[[ $# -le 1 && ( $mode == fast || $mode == direct ) ]]
python3 -B verify_inputs.py
arith=$(python3 -B fixed_path.py dirk14-m6-one-one-nonlocal-constant-live-complete checks.py)
python3 -B "$arith" "$mode"
if [[ $mode == direct ]]; then python3 -B gate.py direct; else python3 -B gate.py; fi
