#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
python3 -B verify_inputs.py
case "${1:-fast}" in
  fast) python3 -B scalar.py ;;
  direct) python3 -B direct.py ;;
  *) exit 2 ;;
esac
