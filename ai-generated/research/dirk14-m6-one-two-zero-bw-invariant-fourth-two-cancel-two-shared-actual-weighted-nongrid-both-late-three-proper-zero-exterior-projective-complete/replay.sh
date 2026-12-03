#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 -B verify_inputs.py
OPENBLAS_NUM_THREADS=1 python3 -B gate.py "$@"
