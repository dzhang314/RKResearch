#!/usr/bin/env bash
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
verifier="${RK_PIN_VERIFIER:-$here/../../tools/verify-inputs-v1.py}"
lean_root="${RK_CHAIN_LEAN_ROOT:-$here/../../lean}"
python3 -B "$verifier" "$here"
(cd "$lean_root" && sha256sum -c "$here/LEAN-SOURCE.sha256")
python3 -B "$here/replay.py" "$@"
