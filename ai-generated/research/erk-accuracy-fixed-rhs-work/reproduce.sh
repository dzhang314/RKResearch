#!/usr/bin/env bash
set -eo pipefail
R=$(realpath "$1")
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1
python prepare.py --repo "$R"
python simulate.py --repo "$R"
python summarize.py
python storage_rescale.py --repo "$R"
sha256sum -c REPRODUCE.sha256
