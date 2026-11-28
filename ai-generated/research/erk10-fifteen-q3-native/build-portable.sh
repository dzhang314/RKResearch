#!/usr/bin/env bash
# Usage: bash build-portable.sh /path/to/lean /path/to/empty-or-resume-cache
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
lean=$(realpath "$1")
mkdir -p "$2"
export LEAN_PATH
LEAN_PATH=$(realpath "$2")
mkdir -p "$LEAN_PATH/RKCert/ReviewedNative"
cd "$here/../../lean"
while IFS= read -r mod; do
  echo "checking $mod"
  "$lean" --threads=1 -o "$LEAN_PATH/RKCert/ReviewedNative/$mod.olean" \
    "RKCert/ReviewedNative/$mod.lean"
done < "$here/portable-modules.txt"
