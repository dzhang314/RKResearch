#!/bin/sh
set -eu
test "$#" = 1 || { echo "Usage: sh reproduce.sh REPO_CHECKOUT" >&2; exit 2; }
export RK_REPO="$1"
mkdir -p core/RKCert/ReviewedNative
python -B prepare.py
python -B gen.py
python -B split.py
python -B pack.py 11 core
python -B nonpiv.py
python -B finish.py
python -B witness.py
