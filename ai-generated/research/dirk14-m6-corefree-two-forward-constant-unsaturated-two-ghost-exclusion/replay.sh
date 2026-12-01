#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
python3 -B verify_inputs.py
if [[ ! -v RK_M5_INPUT_ROOTS ]]; then
    export RK_M5_INPUT_ROOTS="$(cd ..; pwd)"
fi
python3 -B replay.py
