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
for p,ending in (
 ('dirk14-width-twenty-single-value-invariant-cubic-fourth-three-exclusion',
  'Exact one-clock three-node residual and two-clock chronology profiles; third-pivot parent rechecked.'),
 ('dirk14-width-twenty-three-pure-indicators-nonzero-legendre-multiplier',
  '42 Gaussian cross primitives and 140 four-column inverse-head systems verified in a complete split reduction.')):
    folder=next(r/p for r in roots if (r/p/'SHA256SUMS').is_file()
                and sha256((r/p/'SHA256SUMS').read_bytes()).hexdigest()==pins[p])
    assert check_output(['bash',str(folder/'replay.sh'),mode],env=environ).endswith((ending+'\n').encode())
if mode=='fast':
    import sympy as S
    a,z=S.symbols('a z'); y=3*z
    mu_d=(z-3*a)*(z-a)/3
    assert S.cancel((a*a-z*z-mu_d)/(a-z)-4*z/3)==0
    assert S.cancel((z*z-a*a+mu_d)/(z-a)-4*z/3)==0
    assert S.factor(y*y-a*a+mu_d-(y-a)*4*z/3)==16*z*z/3
    assert S.factor(y*y-z*z-(y-z)*4*z/3)==8*(y-z)*z/3
else:
    from itertools import product
    for a,z in product(map(F,range(-3,6)),repeat=2):
        if a==z:continue
        y=3*z; mu_d=(z-3*a)*(z-a)/3
        assert (a*a-z*z-mu_d)/(a-z)==(z*z-a*a+mu_d)/(z-a)==4*z/3
        assert y*y-a*a+mu_d-(y-a)*4*z/3==16*z*z/3
        assert y*y-z*z-(y-z)*4*z/3==8*(y-z)*z/3
L=[1,-56,756,-4200,11550,-16632,12012,-3432]
assert sum(x for x in L)==-1 and sum(x*3**i for i,x in enumerate(L))!=0
print('Exact cubic chronology, two-receiver localization, and independent exterior multiplier guards checked.')
PY
