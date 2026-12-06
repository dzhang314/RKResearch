#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp "$here/../rooted-tree-butcher-verner-linear-space-cat/verify.py" "$tmp/bv.py"
cp "$here/check.py" "$tmp/check.py"
(cd "$tmp"; patch -s -p0 < "$here/bv-prefix.patch"; PYTHONDONTWRITEBYTECODE=1 python check.py)
