#!/usr/bin/env bash
# cold replay, Linux GNU timeout
# bash replay.sh /path/to/lean /path/to/SquareArithmetic.lean /path/to/interval_replay.py /new/output
set -euo pipefail
here=$(cd -- "$(dirname -- "$0")" && pwd)
lean=$(realpath "$1")
arithmetic=$(realpath "$2")
interval=$(realpath "$3")
out=$4
mkdir -p "$out"
out=$(cd "$out" && pwd)
tmp=$(mktemp -d "$out/generated.XXXX")
trap 'rm -rf -- "$tmp"' EXIT
(cd "$here"; sha256sum -c SHA256SUMS)
python3 -B "$here/generate.py" "$interval" "$tmp"
for f in "$tmp"/*.lean; do cmp -s "$f" "$here/${f##*/}"; done
cp "$arithmetic" "$tmp/ERK12QZeroSquareArithmetic.lean"
cp "$here/ERK12QZeroSquareMemo.lean" "$tmp/"
export LEAN_PATH="$out"
cd "$tmp"
for file in ERK12QZeroSquareArithmetic.lean ERK12QZeroSquareMemo.lean ERK12QZeroSquareMemoPair*.lean ERK12QZeroSquareAllPairs.lean; do
  printf '%s\n' "$file"
  time timeout --kill-after=2s "${CAP:-28}s" "$lean" -j1 -M1700 -o "$out/${file%.lean}.olean" "$file"
done
