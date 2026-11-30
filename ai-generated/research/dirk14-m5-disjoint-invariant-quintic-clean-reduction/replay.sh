#!/usr/bin/env bash
set -euo pipefail
here=$(cd -- "$(dirname -- "$0")" && pwd)
for item in \
 'cf26ec340b6f4a26eab35eb4a6c72ece3de37aaf7e512aa39dbee2bc64ddf3da dirk14-m5-disjoint-identity-quintic' \
 '35226639858068806c3e59d4f5ee3bf43b4fae673beaa171d564ec4fac9a371e dirk14-m5-disjoint-invariant-quintic-constant-remainder'
do
 read -r sha dir <<< "$item"
 ( cd "$here/../$dir"
   printf '%s  %s\n' "$sha" SHA256SUMS | sha256sum -c --strict
   sha256sum -c --strict SHA256SUMS
   python3 -B replay.py)
done
