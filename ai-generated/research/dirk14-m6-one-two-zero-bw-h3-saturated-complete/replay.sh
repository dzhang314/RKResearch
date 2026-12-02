#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
mode=fast
if [[ $# -gt 0 ]]; then mode=$1; fi
[[ $# -le 1 && ( "$mode" == fast || "$mode" == direct ) ]]
python3 -B verify_inputs.py
driver=$(python3 -B fixed_path.py)
python3 -B "$driver" "$mode"
python3 -B coordinate.py "$mode"
