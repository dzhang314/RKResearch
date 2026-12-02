#!/usr/bin/env bash
set -euo pipefail
packet="$(cd "$(dirname "$0")" && pwd)"
repo="$(git -C "$packet" rev-parse --show-toplevel)"
lean="$(realpath "$1")"
out="$(realpath -m "$3")"
mkdir -p "$out"
if [ -n "$(ls -A "$out")" ]; then echo 'The output directory must be empty' >&2; exit 1; fi
export LEAN_PATH="$out:$2"
cd "$packet"
sha256sum -c SHA256SUMS
while IFS=$'\t' read -r i module source sha _; do
    test "$(sha256sum "$repo/$source" | cut -d' ' -f1)" = "$sha"
    object="$out/${module//./\/}.olean"
    mkdir -p "$(dirname "$object")"
    (cd "$repo" && timeout 30s "$lean" -j1 -M2200 -o "$object" "$source")
    echo "PASS public $i $module"
done < <(tail -n +2 PUBLIC_REPLAY_ORDER.tsv)
while IFS=$'\t' read -r i source sha; do
    test "$(sha256sum "$source" | cut -d' ' -f1)" = "$sha"
    timeout 30s "$lean" -j1 -M2200 -o "$out/${source%.lean}.olean" "$source"
    echo "PASS local $i $source"
done < <(tail -n +2 SOURCE_ORDER.tsv)
