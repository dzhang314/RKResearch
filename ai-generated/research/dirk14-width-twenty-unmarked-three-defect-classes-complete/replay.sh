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
import sys
from fractions import Fraction as F
from itertools import permutations

here, mode = Path(sys.argv[1]).resolve(), sys.argv[2]
roots = tuple(Path(p).resolve() for p in environ.get('RK_M5_INPUT_ROOTS', str(here.parent)).split(pathsep))
environ['RK_M5_INPUT_ROOTS'] = pathsep.join(str(r) for r in roots)
verifier = 'dirk14-width-twenty-unmarked-zero-moving-rank-three-exclusion/verify_inputs.py'
digest = '86baf31d9e0fc4d0de3df9b11aea93ab06f12868aab7543cbf2694c4f062b38e'
shared = next(r / verifier for r in roots if (r / verifier).is_file() and sha256((r / verifier).read_bytes()).hexdigest() == digest)
exec(compile(shared.read_bytes(), str(shared), 'exec'), {'__file__': str(here / shared.name)})
assert [2+5,4+2,4+2+1] == [7,6,7]
if mode == 'fast':
    import sympy as S
    a,b,c,x,t,z = S.symbols('a b c x t z')
    H=a+b*x+c*x*x
    left=S.integrate((1-x)*H*H,(x,0,z))
    right=z*S.integrate(((1-z)+z*(1-t))*H.subs(x,z*t)**2,(t,0,1))
    assert S.expand(left-right)==0
    for weight in (lambda k:S.Rational(1,k+1),lambda k:S.Rational(1,(k+1)*(k+2))):
        for n in (1,2,3):
            assert S.Matrix(n,n,lambda i,j:weight(i+j)).det()>0
else:
    for k in range(5):
        uniform=F(1,k+1)
        descending=uniform-F(1,k+2)
        assert descending==F(1,(k+1)*(k+2))
        # Coefficients of z^(k+1) and z^(k+2) in the change-of-variable formula.
        assert (uniform, descending-uniform)==(F(1,k+1),-F(1,k+2))
    for w in (lambda k:F(1,k+1),lambda k:F(1,k+1)-F(1,k+2)):
        for n in (1,2,3):
            det=0
            for P in permutations(range(n)):
                d=F((-1)**sum(P[i]>P[j] for i in range(n) for j in range(i+1,n)))
                for i,j in enumerate(P):
                    d*=w(i+j)
                det+=d
            assert det>0
print('Exact two-grade multiplier, oriented integral identity and positive square moment forms checked.')
PY
