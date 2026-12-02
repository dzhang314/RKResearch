#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
[[ $# == 0 || ( $# == 1 && $1 == direct ) ]]
python3 -B verify_inputs.py
printf '%s\n' 'At least one exterior before p, at most one before fourth distinct weighted debut, none before third.' 'Two physical timing types remain; no unrestricted lower bound asserted.'
