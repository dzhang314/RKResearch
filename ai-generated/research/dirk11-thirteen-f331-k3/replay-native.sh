#!/usr/bin/env bash
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
generated="$(cd "$here/../.." && pwd)"
q="$(mktemp -d)"
trap 'rm -f "$q/data.txt"; rmdir "$q"' EXIT
python3 -B "$here/generate-f331.py" "$here/tableau.json" "$q/data.txt"
python3 -B - "$generated/lean/RKCert/ReviewedNative/DIRK11ThirteenF331.lean" "$q/data.txt" <<'PY'
from pathlib import Path
import sys
s,d=map(lambda p:Path(p).read_text(),sys.argv[1:])
assert s.split('-- BEGIN GENERATED F331 DATA\n',1)[1].split('-- END GENERATED F331 DATA',1)[0]==d
PY
cd "$generated/lean"
lake build RKCert.ReviewedNative.DIRK11ThirteenF331
lake env lean "$here/native-audit.lean"
