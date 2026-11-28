#!/usr/bin/env bash
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
gen="$(cd "$here"/../.. && pwd)"
tmp="$(mktemp -d)"
trap 'rm -f "$tmp/DIRK12TwoCopiesF13Data.lean"; rmdir "$tmp"' EXIT
(cd "$here"; sha256sum -c tableau-source.sha256)
python3 -B "$here/generate-small-flags.py" "$here/tableau18-F13.json" "$tmp/DIRK12TwoCopiesF13Data.lean"
cmp "$tmp/DIRK12TwoCopiesF13Data.lean" "$gen/lean/RKCert/ReviewedNative/DIRK12TwoCopiesF13Data.lean"
cd "$gen/lean"
while IFS= read -r m; do lake build "$m"; done < "$here/native-modules.txt"
lake env lean "$here/native-audit.lean"
