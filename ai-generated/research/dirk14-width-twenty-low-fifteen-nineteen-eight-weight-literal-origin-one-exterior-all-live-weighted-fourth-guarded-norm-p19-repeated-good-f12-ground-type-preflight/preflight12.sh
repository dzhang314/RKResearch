#!/usr/bin/env bash
set -euo pipefail
test "$#" -eq 0
here="$(cd "$(dirname "$0")" && pwd)"
verifier="${RK_PIN_VERIFIER:-$here/../../tools/verify-inputs-v1.py}"
python3 -B "$verifier" "$here"
timeout -s KILL 12s python3 -B "$here/preflight12.py"
