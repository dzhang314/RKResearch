#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 -B verify_inputs.py
python3 -B dispatch.py "$@"
if [ "${RK_SIGNED_NONGRID_DEEP:-0}" = 1 ]; then
  python3 -B replay_parent.py "$@" >&2
fi
