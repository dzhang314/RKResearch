#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
[[ $# == 0 || ( $# == 1 && $1 == direct ) ]]
python3 -B verify_inputs.py
printf '%s\n' 'Exact eta=2 dispatcher: 3 proper predecessors; before fourth and after fourth crossed with all positions of the first copy.' 'In this guarded both-late nongrid chart eta=0 or 1, and i3=12 or 13; no unrestricted stage bound.'
