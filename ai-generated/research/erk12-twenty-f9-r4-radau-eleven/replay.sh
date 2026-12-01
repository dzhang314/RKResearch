#!/bin/sh
set -eu
cd "$(dirname "$0")"
python3 -B exact.py
python3 -B profiles.py
python3 -B build.py
python3 -B literal.py
sha256sum -c MANIFEST.sha256
