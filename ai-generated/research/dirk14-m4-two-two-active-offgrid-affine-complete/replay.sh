#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
export RK_RESEARCH_INPUTS="$(cd -- "${RK_RESEARCH_INPUTS:-..}" && pwd)"
python3 -B verify_inputs.py
python3 -B replay.py
(
  cd -- "$RK_RESEARCH_INPUTS/dirk14-m4-two-two-active-constant-exclusion"
  sha256sum -c SHA256SUMS
  bash replay.sh
)
