#!/usr/bin/env bash
set -eo pipefail
SRC=$(realpath "$1")
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1
python native_anchor.py --source "$SRC"
for q in 32 64; do
 python replay_anchor.py --source "$SRC" "$q"
 python replay_anchor.py --source "$SRC" "$q" --global-mode
done
python summarize.py --source "$SRC"
sha256sum -c REPRODUCE.sha256
