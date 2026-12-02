#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 -B verify_inputs.py
python3 -B fixed.py "$@"
if test "$#" -gt 0; then
  python3 -B symbolic_direct.py
else
  python3 -B symbolic.py
fi
python3 -B replay_parent.py "$@"
