#!/usr/bin/env bash
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
generated="$(cd "$here/../.." && pwd)"
q="$(mktemp -d)"
trap 'rm -f "$q/DIRK12Local17FlagData.lean" "$q/DIRK12Local13And23FlagData.lean"; rmdir "$q"' EXIT
python3 -B "$here/generate-integer-flags.py" "$here/local17.json" "$q" DIRK12Local17Flag
python3 -B "$here/generate-integer-flags.py" "$here/local13-23.json" "$q" DIRK12Local13And23Flag
for name in DIRK12Local17Flag DIRK12Local13And23Flag; do
    cmp "$q/$name"Data.lean "$generated/lean/RKCert/ReviewedNative/$name"Data.lean
done
cd "$generated/lean"
lake build RKCert.ReviewedNative.DIRK12AllLocal
lake env lean "$here/native-audit.lean"
