#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
python3 -B verify_inputs.py
case "${1:-}" in
  '') ;;
  --cold)
    (cd ../dirk14-m5-corefree-cubic-hiding && python3 -B replay.py)
    (cd ../dirk14-m5-one-forward-local-fourth-reduction && python3 -B replay.py)
    (cd ../dirk14-m5-one-one-local-identity-no-active-pole && bash replay.sh)
    (cd ../dirk14-m5-one-one-local-identity-active-pole && bash replay.sh)
    (cd ../dirk14-m5-one-one-invisible-literal-suffix && python3 -B replay.py)
    (cd ../dirk14-m5-one-one-raw-cubic-suffix && python3 -B replay.py)
    (cd ../dirk14-m5-one-one-invisible-late-head-exclusion && bash replay.sh)
    (cd ../dirk14-m5-one-one-invisible-first-clean-gap-exclusion && bash replay.sh)
    (cd ../dirk14-m5-one-one-invisible-all-heads-early-exclusion && bash replay.sh)
    ;;
  *) printf 'Usage: bash replay.sh [--cold]\n' >&2; exit 2 ;;
esac
