#!/bin/sh
set -eu
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
python3 -B last-clock-census.py last-clock-candidates.json >last-clock.txt
python3 -B released-u-ratio-primes.py >ratio-primes.txt
python3 -B released-u-batch.py >ordinary-and-stable.txt
python3 -B pair-anchor-batch.py >pair-counts.txt
python3 -B pair-anchor-masks.py >final-masks.txt
tail -1 ordinary-and-stable.txt
tail -1 pair-counts.txt
tail -1 final-masks.txt
