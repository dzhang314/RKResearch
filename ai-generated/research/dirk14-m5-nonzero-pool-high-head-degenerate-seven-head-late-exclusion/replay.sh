#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
python3 -B verify_inputs.py
python3 -B replay.py
if python3 -B -c 'import flint' >/dev/null 2>&1; then
    python3 -B flint_replay.py
fi
