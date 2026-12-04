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
from fractions import Fraction as F
from itertools import product
import sys

here, mode = Path(sys.argv[1]).resolve(), sys.argv[2]
roots = tuple(Path(p).resolve() for p in environ.get('RK_M5_INPUT_ROOTS', str(here.parent)).split(pathsep))
environ['RK_M5_INPUT_ROOTS'] = pathsep.join(str(r) for r in roots)
verifier = 'dirk14-width-twenty-unmarked-zero-moving-rank-three-exclusion/verify_inputs.py'
digest = '86baf31d9e0fc4d0de3df9b11aea93ab06f12868aab7543cbf2694c4f062b38e'
shared = next(r / verifier for r in roots if (r / verifier).is_file() and sha256((r / verifier).read_bytes()).hexdigest() == digest)
exec(compile(shared.read_bytes(), str(shared), 'exec'), {'__file__': str(here / shared.name)})
if mode=='fast':
    import sympy as S
    a,z,r=S.symbols('a z r',nonzero=True)
    mu=(z-3*a)*(z-a)/(3*a*a)
    lam=a*(S.Rational(4,3)-mu)
    T=z*z/(2*(z-a))
    assert S.cancel(mu*T-(z-a/3)-(z**3-3*a*z*z-6*a*a*z+2*a**3)/(6*a*a))==0
    assert S.cancel((a+z-lam)/mu-a-(z-a/3)/mu)==0
    assert S.rem(r**3-3*r*r-6*r+2,r*r-4*r+1,r)==1-3*r
    U=z*z*(z*z-2*a*z-2*a*a)/4
    assert S.expand(U.subs(z,3*a)-9*a**4/4)==0
else:
    for a,z in product(range(-5,6),repeat=2):
        if not (a and z) or a==z: continue
        mu=F((z-3*a)*(z-a),3*a*a)
        lam=a*(F(4,3)-mu)
        T=F(z*z,2*(z-a))
        assert mu*T-(z-F(a,3))==F(z**3-3*a*z*z-6*a*a*z+2*a**3,6*a*a)
        assert a+z-lam-a*mu==z-F(a,3)
        if z==3*a:
            assert F(z*z*(z*z-2*a*z-2*a*a),4)==F(9*a**4,4)!=0
    for r in map(F,range(-6,8)):
        assert r**3-3*r*r-6*r+2==(r+1)*(r*r-4*r+1)+1-3*r
assert F(1,9)-F(4,3)+1!=0 and 9-12+1!=0
print('Exact original two-clock scalar formulas and Gaussian quadratic/cubic incompatibility checked.')
PY
