#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../../.."
d=ai-generated/research/sdirk8-clean-gamma-compact-arithmetic
R=ai-generated/lean/RKCert/ReviewedNative
C=ai-generated/research/sdirk-eight-depth-nine-source-projective-singular-residue-cuts/controls.json
strip(){ sed -E 's/ elapsed [0-9.]+( RSS_KB [0-9]+)?$//; s/^(exact Newton face chain and disjoint repeated roots PASS) [0-9.]+$/\1/'; }
python -B "$d/gamma-zero-jets.py" "$R" | strip | diff -u "$d/gamma-zero.expected.txt" -
python -B "$d/singular-r-support.py" "$R" "$C" | strip | diff -u "$d/singular-r.expected.txt" -
python -B "$d/singular-projective-fibers-v2.py" "$R" "$C" | strip | diff -u "$d/singular-projective.expected.txt" -
