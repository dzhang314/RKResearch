#!/bin/sh
set -eu
cd "$(dirname "$0")"
python -B split_holdout.py --workers 2
python -B analyze.py > analysis.txt
