#!/usr/bin/env bash
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
R="$(cd "${1:-$(dirname "$HERE")}" && pwd)"
TMP="$(mktemp -d)"
trap 'rm -rf "$TMP"' EXIT
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1
python "$HERE/affine.py" --repo "$R" --out "$TMP/affine-quotient.json.gz"
python "$HERE/nonlinear.py" --repo "$R" --out "$TMP/nonlinear-envelopes.json.gz"
python - "$TMP" <<'PY'
import gzip,hashlib,pathlib,sys
p=pathlib.Path(sys.argv[1])
E={'affine-quotient.json.gz':'a4ccd3199dbf548c1c9e041563118927c0dd57db1255ffcf4e50b4e412741208',
   'nonlinear-envelopes.json.gz':'fb19bc2b52b0100476171c746be43fc490dc271e913befd6dcf3841185981403'}
for name,h in E.items():
    assert hashlib.sha256(gzip.decompress((p/name).read_bytes())).hexdigest()==h,name
    print(name, 'uncompressed SHA256 verified', h)
PY
