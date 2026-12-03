#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
python -B verify_inputs.py
python -B endpoint_replays.py "$@"
