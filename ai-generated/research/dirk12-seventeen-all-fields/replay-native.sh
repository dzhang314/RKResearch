#!/usr/bin/env bash
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
generated="$(cd "$here"/../.. && pwd)"
tmp="$(mktemp -d)"
trap 'rm -f "$tmp/crt-data.txt"; rmdir "$tmp"' EXIT
python3 -B "$here/generate-field-crt.py" "$here" "$tmp/crt-data.txt"
python3 -B - "$tmp/crt-data.txt" \
    "$generated/lean/RKCert/ReviewedNative/DIRK12BooleSeventeenPrimeCRTCore.lean" <<'PY'
from pathlib import Path
import sys
want,src=(Path(q).read_text() for q in sys.argv[1:])
have=src.split('-- BEGIN GENERATED CRT DATA',1)[1].split('-- END GENERATED CRT DATA',1)[0]
assert want.strip()==have.strip(), 'the generated CRT flag data do not reproduce byte-for-byte'
print('CRT literal and flags: byte-identical.')
PY
cd "$generated/lean"
lake build RKCert.ReviewedNative.DIRK12BooleSeventeenPrimeCRTCore \
           RKCert.ReviewedNative.DIRK12BooleSeventeenPrimeCRT
lake env lean "$here/native-audit.lean"
