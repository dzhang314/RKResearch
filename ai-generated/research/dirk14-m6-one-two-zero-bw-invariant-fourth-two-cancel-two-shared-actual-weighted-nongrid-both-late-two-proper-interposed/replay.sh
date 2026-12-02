#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
python3 verify_inputs.py
python3 symbolic.py "$@"
python3 real.py "$@"
