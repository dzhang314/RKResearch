#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export OPENBLAS_NUM_THREADS=1
python -B run.py | tee run.txt
python -B analyze.py | tee analysis.txt
python -B limit_map.py | tee limit-analysis.txt
