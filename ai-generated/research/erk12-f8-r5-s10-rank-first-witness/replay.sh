#!/bin/sh
set -eu
cd "$(dirname "$0")"
python3 -B pathways.py
python3 -B rankphysical.py
sha256sum -c MANIFEST.sha256
