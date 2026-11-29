#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c manifest.sha256
t="$(mktemp -d)"
trap 'rm -rf "$t"' EXIT HUP INT TERM
python3 -B build22.py --emit "$t/tableau.json" --integer "$t/literal.txt"
cmp candidate22.json "$t/tableau.json"
${CXX:-c++} -std=c++17 -O3 replay_graft.cpp -lgmpxx -lgmp -o "$t/graft"
"$t/graft" "$t/literal.txt"
