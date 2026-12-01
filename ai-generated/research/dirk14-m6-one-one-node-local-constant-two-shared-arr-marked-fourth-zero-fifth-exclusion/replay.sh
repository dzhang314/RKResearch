#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
python3 -B verify_inputs.py
python3 -B exact_coefficients.py
python3 -B scalar.py "${1:-fast}"
