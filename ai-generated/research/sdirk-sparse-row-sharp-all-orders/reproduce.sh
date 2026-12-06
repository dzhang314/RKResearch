#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
node boundary-replay.js | diff -u boundary-expected.txt -
node witness-replay.js | diff -u witness-expected.txt -
printf '%s\n' 'Both exact common-diagonal sparse replays match.'
