#!/bin/sh
set -eu
cd "$(dirname "$0")"
python -B chain.py > exact-replay.txt
python -B compare.py --workers 2
python -B analyze.py > analysis.txt
python -B replay_selected.py > selected-replay.txt
