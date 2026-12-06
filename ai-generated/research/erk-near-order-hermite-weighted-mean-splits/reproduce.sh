#!/bin/sh
set -eu
cd "$(dirname "$0")"
python -B parametric.py > parametric-replay.txt
python -B split_profiles.py > split-replay.txt
python -B factorization.py > factorization-replay.txt
python -B global_check.py > global-replay.txt
python -B special_flows.py > special-replay.txt
