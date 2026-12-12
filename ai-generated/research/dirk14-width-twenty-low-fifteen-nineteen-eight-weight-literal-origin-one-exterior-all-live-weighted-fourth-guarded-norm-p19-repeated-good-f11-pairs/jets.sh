#!/usr/bin/env bash
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
verifier="${RK_PIN_VERIFIER:-$here/../../tools/verify-inputs-v1.py}"
test "$#" -eq 2
python3 -B "$verifier" "$here"
timeout -s KILL 30s python3 -B "$here/pairs.py" jets "$1" "$2"
