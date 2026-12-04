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
    x,a,z,y,d0,d1,h,T,A,B=S.symbols('x a z y d0 d1 h T A B')
    J=lambda P:S.integrate(P,x)
    tap=S.solve(a*T+z*(z-T)-z*z/2,T)[0]
    assert S.cancel(a*a*tap+z*z*(z-tap)-z**3/3-z*z*(z-3*a)/6)==0
    assert S.cancel(a**3*tap+z**3*(z-tap)-z**4/4-z*z*(z*z-2*a*z-2*a*a)/4)==0
    q=x*x-A*x+B
    assert S.solve([J(q).subs(x,y),J(x*q).subs(x,y)],(A,B))=={A:y,B:y*y/6}
    for degree, expected in ((0,-h*(a+z)*(d0-d1)),(1,-2*a*z*h*(a+z)*(d0-d1))):
        m=S.Matrix([[c**degree,c**(degree+1),g,k] for c,g,k in
                    ((a,d0,-h),(a,d1,-h),(z,0,h),(y,0,0))])
        assert S.factor(m.det().subs(y,a+z)-expected)==0
    p=x*x-y*x+y*y/6
    assert S.factor(J(J(p))*(x-y)*p-J((x-y)*p)*J(p))==x*x*y*(x-y)**4/72
else:
    from itertools import permutations, product
    def pmul(u,v):
        out=[F(0)]*(len(u)+len(v)-1)
        for i,a in enumerate(u):
            for j,b in enumerate(v):
                out[i+j]+=a*b
        return out
    def psub(u,v):
        assert len(u)==len(v)
        return [a-b for a,b in zip(u,v)]
    def prim(p):
        return [F(0)]+[F(a,i+1) for i,a in enumerate(p)]
    def det(m):
        n=len(m)
        ans=F(0)
        for p in permutations(range(n)):
            term=(-1)**sum(p[i]>p[j] for i in range(n) for j in range(i+1,n))
            for row,col in enumerate(p): term*=m[row][col]
            ans+=term
        return ans
    for a,z in product(map(F,range(-4,6)),repeat=2):
        if not a or not z or a==z: continue
        tap=z*z/(2*(z-a)); diag=z-tap
        assert tap+diag==z and a*tap+z*diag==z*z/2
        assert a*a*tap+z*z*diag-z**3/3==z*z*(z-3*a)/6
        assert a**3*tap+z**3*diag-z**4/4==z*z*(z*z-2*a*z-2*a*a)/4
        y=a+z
        for h,d0,d1 in ((F(2),F(4),F(-3)),(F(-7),F(1,2),F(5))):
            rows=((a,d0,-h),(a,d1,-h),(z,F(0),h),(y,F(0),F(0)))
            assert det([[1,c,g,H] for c,g,H in rows])==-h*y*(d0-d1)
            assert det([[c,c*c,g,H] for c,g,H in rows])==-2*a*z*h*y*(d0-d1)
    assert det([[F(-1,2),F(1)],[F(-1,3),F(1,2)]])==F(1,12)
    assert -F(1,2)+F(1,6)==-F(1,3) and -F(1,3)+F(1,12)==-F(1,4)
    p=[F(1,6),F(-1),F(1)]
    q=pmul([-1,1],p)
    lhs=psub(pmul(prim(prim(p)),q),pmul(prim(q),prim(p)))
    assert lhs==[F(0),F(0),F(1,72),F(-4,72),F(6,72),F(-4,72),F(1,72),F(0)]
print('Exact two-clock, class-profile, and third-exterior primitive determinant checks.')
PY
