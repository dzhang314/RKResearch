#!/bin/sh
# The previous exact coefficient tests used by this comparison transfer.
set -eu
cd "$(dirname "$0")/.."
python -B erk12-nineteen-neutral-two-adjoint-affine-tail/replay.py
python -B erk12-nineteen-five-head-three-adjoint-noninvariant-eighth-second-thirteen-complete/replay.py
python -B erk12-nineteen-five-head-three-adjoint-noninvariant-eighth-head-thirteen-complete/replay.py
