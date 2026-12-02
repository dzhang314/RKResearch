#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 -B verify_inputs.py
python3 -B formal.py "$@" | diff -u cofactors.json -
printf '%s\n' 'Three original signed residuals exactly (X−P) times fixed rational cofactors.'
python3 -B gate.py "$@"
