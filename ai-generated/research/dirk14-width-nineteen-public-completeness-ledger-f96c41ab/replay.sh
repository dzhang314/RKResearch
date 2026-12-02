#!/usr/bin/env bash
set -euo pipefail
test "$#" = 1 || { echo 'usage: bash replay.sh /absolute/repos/RKResearch' >&2; exit 2; }
cd "$(dirname "$0")"
rev=f96c41ab2d560d4958ee8d8209d740dd3105079d
test "$(git -C "$1" rev-parse "$rev^{commit}")" = "$rev"
printf 'Verified immutable public Git object %s\n' "$rev"
while IFS=$'\t' read -r expected packet; do
 target="$rev:ai-generated/research/$packet/README.md"
 if git -C "$1" cat-file -e "$target" 2>/dev/null; then actual=present; else actual=absent; fi
 test "$actual" = "$expected"
 printf '%s\t%s\n' "$actual" "$packet"
done < TARGETS.tsv
