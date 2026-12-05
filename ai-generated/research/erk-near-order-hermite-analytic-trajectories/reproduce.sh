#!/bin/sh
set -eu
cd "$(dirname "$0")"
python -B trajectory.py --workers "${WORKERS:-2}"
python -B analyze.py > analysis.txt
