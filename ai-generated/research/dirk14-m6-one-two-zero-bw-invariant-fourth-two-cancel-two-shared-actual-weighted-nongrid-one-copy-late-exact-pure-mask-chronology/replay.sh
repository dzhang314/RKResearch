#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
test "$#" -le 1
test "$#" -eq 0 || test "$1" = direct
python3 -B verify_inputs.py
printf '%s\n' 'Literal mask-and-head ledger: i1=12, i2=13, i3=14, 6<=p<=11, at most five signed-only predecessors of p in reverse.'
