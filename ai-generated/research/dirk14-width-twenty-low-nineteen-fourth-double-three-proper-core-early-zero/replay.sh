#!/usr/bin/env bash
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
verifier="${RK_PIN_VERIFIER:-$here/../../tools/verify-inputs-v1.py}"
test "$#" -eq 0
(cd "$here" && sha256sum --check SHA256SUMS)
python3 -I -B "$verifier" "$here"
timeout 5s python3 -I -B "$here/roles35.py"
