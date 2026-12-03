#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
case "${1:-}" in ''|direct) ;; *) exit 2;; esac
python3 -B verify_inputs.py
printf '%s\n' 'All four one-exterior positions plus both remaining exterior counts are covered by still-valid exact proofs.'
