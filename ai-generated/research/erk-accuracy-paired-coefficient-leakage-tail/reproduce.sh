#!/usr/bin/env bash
set -euo pipefail
here="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
research="${1:-$(cd -- "$here/.." && pwd)}"
export PYTHONDONTWRITEBYTECODE=1
export OPENBLAS_NUM_THREADS=1
python3 "$here/verify.py" | python3 -c 'import sys,hashlib,json; e=json.load(open(sys.argv[1])); raw=sys.stdin.buffer.read(); assert hashlib.sha256(raw).hexdigest()==e["verifyRawSHA256"]; print("exact rational, implicit and analytic verifier PASS")' "$here/expected.json"
python3 "$here/paired_tail.py" --repo "$research" --expected "$here/expected.json"
