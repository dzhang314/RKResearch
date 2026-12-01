#!/bin/sh
set -eu
cd "$(dirname "$0")"
python3 -B structural.py
python3 -B twinexact.py
sha256sum -c MANIFEST.sha256
