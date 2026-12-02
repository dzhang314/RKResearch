#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../dirk14-m5-two-reverse-zero-forward-exclusion"
sha256sum -c SHA256SUMS
python3 -B replay.py
