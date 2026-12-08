#!/usr/bin/env bash
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
verifier="${RK_PIN_VERIFIER:-$here/../../tools/verify-inputs-v1.py}"
python3 -B "$verifier" "$here"
python3 -B "$here/checks.py" "${1:-standard}"
