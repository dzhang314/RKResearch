#!/usr/bin/env bash
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
verifier="${RK_PIN_VERIFIER:-$here/../../tools/verify-inputs-v1.py}"
python3 -B "$verifier" "$here"
(cd "$here/../../lower-bounds/proof-dependencies" && sha256sum -c "$here/DOC_PINNED")
python3 -B "$here/replay.py" "$@"
