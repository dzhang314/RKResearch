#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
node verify.js | diff -u verify.txt -
node independent-reference.js | diff -u independent-reference-expected.txt -
printf '%s\n' 'Both exact variable-diagonal narrow-band replays match.'
