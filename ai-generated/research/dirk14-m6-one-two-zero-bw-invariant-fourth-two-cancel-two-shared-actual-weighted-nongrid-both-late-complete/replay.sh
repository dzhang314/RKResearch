#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
test "$#" -le 1
test "$#" -eq 0 || test "$1" = direct
python3 -B verify_inputs.py
printf '%s\n' 'Dispatch audit: exact physical tail; at least three and at most three proper predecessors of second copy; eta=0,1,2 all excluded.'
