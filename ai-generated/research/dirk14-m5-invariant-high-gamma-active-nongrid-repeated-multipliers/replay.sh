#!/bin/sh
set -eu
cd "$(dirname "$0")"
python3 -B verify_inputs.py
python3 -B replay.py "$@"
