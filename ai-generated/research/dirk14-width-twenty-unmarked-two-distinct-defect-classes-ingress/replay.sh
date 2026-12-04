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
from itertools import permutations
from fractions import Fraction as F
import sys

here, mode = Path(sys.argv[1]).resolve(), sys.argv[2]
roots = tuple(Path(p).resolve() for p in environ.get('RK_M5_INPUT_ROOTS', str(here.parent)).split(pathsep))
environ['RK_M5_INPUT_ROOTS'] = pathsep.join(str(r) for r in roots)
verifier = 'dirk14-width-twenty-unmarked-zero-moving-rank-three-exclusion/verify_inputs.py'
digest = '86baf31d9e0fc4d0de3df9b11aea93ab06f12868aab7543cbf2694c4f062b38e'
shared = next(r / verifier for r in roots if (r / verifier).is_file() and sha256((r / verifier).read_bytes()).hexdigest() == digest)
exec(compile(shared.read_bytes(), str(shared), 'exec'), {'__file__': str(here / shared.name)})
assert 2+4 == 6 and 3+2==5 and 3+3+1==7
if mode=='fast':
    import sympy as S
    x,u,v,a,b,d,e=S.symbols('x u v a b d e')
    P=(x-u)*(x-v)
    J=S.integrate(P,x); K=S.integrate(x*P,x)
    assert S.factor(J.subs(x,u)*K.subs(x,v)-J.subs(x,v)*K.subs(x,u))==u**2*v**2*(u-v)**3/24
    assert S.expand(J.subs(x,u)-u*u*(3*v-u)/6)==0
    def ell(p):return e*p.subs(x,a)-d*p.subs(x,b)
    assert S.expand(3*ell(x*(x-u))-u*ell(x-u)-ell(3*x*x-4*u*x+u*u))==0
else:
    for u,v in permutations((-5,-2,-1,1,3,4),2):
        P=[u*v,-u-v,1]
        def J(t,s):return sum(F(c*t**(j+s+1),j+s+1) for j,c in enumerate(P))
        assert J(u,0)*J(v,1)-J(v,0)*J(u,1)==F(u*u*v*v*(u-v)**3,24)!=0
        assert J(u,0)==F(u*u*(3*v-u),6) and J(v,0)==F(v*v*(3*u-v),6)
    for a,b,u,d,e in permutations((-3,-1,1,2,4,5),5):
        m=[e*a**j-d*b**j for j in range(3)]
        assert 3*(m[2]-u*m[1])-u*(m[1]-u*m[0])==3*m[2]-4*u*m[1]+u*u*m[0]
print('Exact determinant, first-two receiver guard and mask/primitive grade budgets match.')
PY
