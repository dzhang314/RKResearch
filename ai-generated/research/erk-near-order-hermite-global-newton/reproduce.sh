#!/bin/sh
set -eu
cd "$(dirname "$0")"
python -B global_newton.py > exact-replay.txt
python -B fast_newton.py > fast-exact-replay.txt
python -B benchmark.py --workers 2
python -B fast_benchmark.py --workers 2
python -B stress.py > stress-replay.txt
python -B analyze.py > analysis.txt
