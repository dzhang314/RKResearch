#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
python3 -B verify_inputs.py
SYMPY_GROUND_TYPES=flint python3 -B scalar.py
