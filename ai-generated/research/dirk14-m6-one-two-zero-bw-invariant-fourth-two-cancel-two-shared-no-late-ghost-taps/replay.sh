#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 -B verify_inputs.py
python3 -B verify_floor.py
python3 -B tap_check.py "$@"
python3 -B replay_parent.py "$@"
