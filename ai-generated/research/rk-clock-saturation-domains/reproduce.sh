#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
node verify.js | diff -u verify.txt -
printf '%s\n' 'Exact clock-saturation replay matches.'
