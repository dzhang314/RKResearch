#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
node defect-replay.js | diff -u defect-expected.txt -
node dual-replay.js | diff -u dual-expected.txt -
printf '%s\n' 'Both exact replays match.'
