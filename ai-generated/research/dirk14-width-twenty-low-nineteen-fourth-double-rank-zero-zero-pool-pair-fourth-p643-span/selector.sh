#!/usr/bin/env bash
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
(cd "$here" && sha256sum -c SHA256SUMS --quiet)
verifier="${RK_PIN_VERIFIER:-$here/../../tools/verify-inputs-v1.py}"
python3 -B "$verifier" "$here"
exec python3 -B "$here/selector.py"
