#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
[[ $# == 0 || ( $# == 1 && $1 == direct ) ]]
python3 -B verify_inputs.py
printf '%s\n' 'Actual proper predecessors of p: 0/1 excluded in short prefix; 2 exhausted by 0 exterior / exterior before p / first exterior after p.' 'Only 3 proper predecessors remain in this guarded both-late nongrid chart.'
