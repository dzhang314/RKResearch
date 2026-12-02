#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 -B verify_inputs.py
driver=$(python3 -B fixed_path.py)
python3 -B "$driver" "$@"
