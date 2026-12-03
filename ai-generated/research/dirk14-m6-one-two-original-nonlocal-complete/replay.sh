#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
test "$#" -le 1
test "$#" -eq 0 || test "$1" = direct
python3 -B verify_inputs.py
printf '%s\n' 'Original real M6 (1,2) forces actual local d and two live numerical head pools.'
