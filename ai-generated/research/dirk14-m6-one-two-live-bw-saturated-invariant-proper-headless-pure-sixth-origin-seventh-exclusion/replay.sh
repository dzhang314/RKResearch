#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
python verify_inputs.py
python gate.py "$@"
