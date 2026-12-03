#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
test "$#" -le 1
test "$#" -eq 0 || test "$1" = direct
python3 -B verify_inputs.py
printf '%s\n' 'Original nonclass core support: raw bw zero, three/four actual raws, simple fixed clean ordinary support.'
