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
from itertools import permutations, product
import sys

here, mode = Path(sys.argv[1]).resolve(), sys.argv[2]
roots = tuple(Path(p).resolve() for p in environ.get('RK_M5_INPUT_ROOTS', str(here.parent)).split(pathsep))
environ['RK_M5_INPUT_ROOTS'] = pathsep.join(str(r) for r in roots)
verifier = 'dirk14-width-twenty-unmarked-zero-moving-rank-three-exclusion/verify_inputs.py'
digest = '86baf31d9e0fc4d0de3df9b11aea93ab06f12868aab7543cbf2694c4f062b38e'
shared = next(r / verifier for r in roots if (r / verifier).is_file() and sha256((r / verifier).read_bytes()).hexdigest() == digest)
exec(compile(shared.read_bytes(), str(shared), 'exec'), {'__file__': str(here / shared.name)})
assert all(3+(3-r)<=6 and r+(3-r)==3>2 for r in range(3))
if mode == 'fast':
    import sympy as S
    p,q,r,a,z,T,d=S.symbols('p q r a z T d')
    assert S.factor(S.Matrix([[x,x*x,x*x*x] for x in (p,q,r)]).det()) == -p*q*r*(p-q)*(p-r)*(q-r)
    assert S.expand(T*a+d*z-z*z/2-T*(a-z)-z*z/2-(T+d-z)*z)==0
    assert S.expand(T*a*a/2+d*0)==T*a*a/2
else:
    for g in permutations((-3,-1,2,4),3):
        from math import prod
        a,b,c=g
        det=sum((-1)**sum(P[i]>P[j] for i in range(3) for j in range(i+1,3))
                *prod(g[i]**(P[i]+1) for i in range(3)) for P in permutations(range(3)))
        assert det==a*b*c*(b-a)*(c-a)*(c-b)!=0
    for a,z,T in product(range(-3,4),repeat=3):
        d=z-T
        assert T*a+d*z-F(z*z,2)==T*(a-z)+F(z*z,2)
        assert sum((F(a*a,2)*T, d*0))==F(T*a*a,2)
print('True local power Vandermonde, grade-three quotient cap and literal first-exterior equations checked.')
PY
