#!/bin/sh
set -eu
cd "$(dirname "$0")"
D=$(pwd)
export PYTHONDONTWRITEBYTECODE=1
( cd common; python3 -B last-clock-census.py last-clock-candidates.json >last-clock.txt )
python3 -B common/derive-profiles.py "$D" >derive-profiles.txt
for r in negative sixth fifth; do
  case "$r" in
    negative) profile='reflected a=-1/2';;
    sixth) profile='reflected a=2/3';;
    fifth) profile='reflected a=4/5';;
  esac
  ( cd "$r"
    python3 -B ../common/released-u-ratio-primes.py ../common/last-clock-candidates.json "$profile" >ratio-primes.txt
    python3 -B ../common/released-u-batch.py >ordinary-and-stable.txt
    python3 -B ../common/pair-anchor-batch.py >pair-counts.txt
    python3 -B ../common/general-pair-masks.py >final-masks.txt
    printf '%s\n' "$profile"
    tail -1 ordinary-and-stable.txt
    tail -1 pair-counts.txt
    tail -1 final-masks.txt
  )
done
