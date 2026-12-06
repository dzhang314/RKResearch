#!/usr/bin/env bash
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
REPO="$(cd "${1:-$(dirname "$HERE")}" && pwd)"
TMP="$(mktemp -d)"
trap 'rm -rf "$TMP"' EXIT
cp "$HERE"/{design.py,prepare.py,controller.py,verify_controller.py,flow_control.py,run_adaptive.py,analyze.py,verify_observations.py,EXPECTED.sha256} "$TMP/"
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1
cd "$TMP"
python -u prepare.py --repo "$REPO"
python -u verify_controller.py
python -u run_adaptive.py --repo "$REPO"
python analyze.py --repo "$REPO"
python -u verify_observations.py --repo "$REPO"
sha256sum -c EXPECTED.sha256
