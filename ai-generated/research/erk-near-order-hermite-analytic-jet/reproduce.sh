#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export OPENBLAS_NUM_THREADS=1
python -B run_analytic.py
python -B replay_stored.py
python -B stream_poly_check.py
python -B taylor_control.py | tee taylor-analysis.txt
python -B profiles.py
python -B analyze_analytic.py | tee analysis.txt
