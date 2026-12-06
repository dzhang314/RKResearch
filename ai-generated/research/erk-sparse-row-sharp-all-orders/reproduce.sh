#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
node moment-replay.js | diff -u moment-expected.txt -
node witness-replay.js | diff -u witness-expected.txt -
printf '%s\n' 'Both exact sparse-row replays match.'
