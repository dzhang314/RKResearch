#!/usr/bin/env bash
set -euo pipefail
root="$(pwd)"
p="$root/ai-generated/research/dirk12-seventeen-positive-characteristic"
a="$root/ai-generated/research/dirk12-seventeen-all-fields"
old="$root/ai-generated/research/dirk12-eighteen-factorial-boole/boole-target-old.json"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
cd "$tmp"
for q in 13 17 19 23 151; do
    python3 -B "$p/lift.py" "$q" "$a/reverse-fit-f$q.json" 4
done | diff -u "$p/jacobians-and-lifts.txt" -
for q in 13 17 19 23 151; do
    for e in 2 4; do
        m=$((q**e))
        python3 -B "$a/splice.py" "$m" "$old" "boole17-lift-f$q^$e.json" "boole17-tableau-$m.json"
        python3 -B "$a/verify.py" "boole17-tableau-$m.json"
        sha256sum "boole17-tableau-$m.json"
    done
done | diff -u "$p/sample-exact-replay.txt" -
sha256sum -c "$p/sample-tableaux.sha256"
