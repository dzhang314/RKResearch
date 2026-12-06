#!/usr/bin/env bash
set -euo pipefail
export PYTHONDONTWRITEBYTECODE=1
here="$(cd "$(dirname "$0")" && pwd)"
mode="${1:-standard}"
if [[ -v RK_PIN_VERIFIER ]]; then verifier="$RK_PIN_VERIFIER"; else verifier="$here/../../tools/verify-inputs-v1.py"; fi
python3 "$verifier" "$here"
python3 "$here/checks.py" "$mode"
