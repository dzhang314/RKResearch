#!/bin/sh
set -eu
cd "$(dirname "$0")"
node replay.js | diff -u expected-js.txt -
python -B verify.py | diff -u verify.txt -
