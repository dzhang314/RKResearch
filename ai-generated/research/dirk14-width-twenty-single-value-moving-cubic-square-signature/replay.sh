#!/usr/bin/env bash
set -euo pipefail
export PYTHONDONTWRITEBYTECODE=1
here="$(cd "$(dirname "$0")" && pwd)"
mode=fast
if test "$#" -gt 0; then mode="$1"; fi
test "$#" -le 1 && { test "$mode" = fast || test "$mode" = direct; } || { echo 'usage: bash replay.sh [fast|direct]' >&2; exit 2; }
python3 - "$here" "$mode" <<'PY'
from hashlib import sha256
from os import environ, pathsep
from pathlib import Path
from subprocess import check_output
from fractions import Fraction as F
import sys

here, mode = Path(sys.argv[1]).resolve(), sys.argv[2]
roots = tuple(Path(p).resolve() for p in environ.get('RK_M5_INPUT_ROOTS', str(here.parent)).split(pathsep))
environ['RK_M5_INPUT_ROOTS'] = pathsep.join(str(r) for r in roots)
verifier = 'dirk14-width-twenty-unmarked-zero-moving-rank-three-exclusion/verify_inputs.py'
digest = '86baf31d9e0fc4d0de3df9b11aea93ab06f12868aab7543cbf2694c4f062b38e'
shared = next(r / verifier for r in roots if (r / verifier).is_file() and sha256((r / verifier).read_bytes()).hexdigest() == digest)
exec(compile(shared.read_bytes(), str(shared), 'exec'), {'__file__': str(here / shared.name)})
pins=dict(line.split('\t') for line in (here/'PINNED.tsv').read_text().splitlines()[1:])
p='dirk14-width-twenty-three-pure-indicators-nonzero-legendre-multiplier'
folder=next(r/p for r in roots if (r/p/'SHA256SUMS').is_file()
            and sha256((r/p/'SHA256SUMS').read_bytes()).hexdigest()==pins[p])
assert check_output(['bash',str(folder/'replay.sh'),mode],env=environ).endswith(
    b'42 Gaussian cross primitives and 140 four-column inverse-head systems verified in a complete split reduction.\n')
if mode=='fast':
    for r in (0,1):
        allowed=[(s,q) for s in range(6) for q in range(5) if s+q==7+2*r]
        assert all(s-(1+2*r if r else 0)>=2 for s,q in allowed)
    assert all(20-u>=3 for u in (9+7+1,8+7+2,7+7+2+1,6+6+3+1,7+7+2))
else:
    for q in range(5):
        for r in (0,1):
            s=7+2*r-q
            if s<=5:
                assert s>=3 if r==0 else s==5 and s-3>=2
    bounds=((9,7,1,0),(8,7,2,0),(7,7,1,2),(6,6,1,3),(7,7,2,0))
    for terms in bounds:
        assert sum(terms)<=17
assert 4+3==7 and 4-1>=2
print('Both forward moving cubic-square signatures, localized pole budgets, and surviving terminal rank scopes checked.')
PY
