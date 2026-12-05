#!/bin/sh
set -eu
cd "$(dirname "$0")"
python -B contraction.py > contraction-replay.txt
python -B holdout.py --workers 2
python -B analyze.py > analysis.txt
