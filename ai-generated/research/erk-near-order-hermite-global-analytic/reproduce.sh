#!/bin/sh
set -eu
cd "$(dirname "$0")"
python -B analytic_newton.py > exact-replay.txt
python -B verify_primitives.py > primitive-replay.txt
python -B benchmark_analytic.py --workers 2
python -B stress.py > stress-replay.txt
python -B analyze.py > analysis.txt
python -B replay_selected.py > selected-replay.txt
