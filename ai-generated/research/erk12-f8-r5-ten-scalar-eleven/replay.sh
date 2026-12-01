#!/bin/sh
set -eu
cd "$(dirname "$0")"
python3 -B pathways.py
python3 -B physical11.py
sha256sum -c MANIFEST.sha256
