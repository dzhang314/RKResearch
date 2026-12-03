#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
test "$#" -le 1
test "$#" -eq 0 || test "$1" = direct
python3 -B verify_inputs.py
printf '%s\n' 'Both actual forward-core class traces force indicator masks, so the genuine one-direction fifth is impossible.'
