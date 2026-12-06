#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "${BASH_SOURCE[0]}")"
node rank-defect-replay.js | diff -u rank-defect-expected.txt -
node exact-flow-replay.js | diff -u exact-flow-expected.txt -
sha256sum -c SHA256SUMS
