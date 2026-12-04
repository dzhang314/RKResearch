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
p='dirk14-width-twenty-single-clock-two-values-fourth-three-third-pivot-exclusion'
folder=next(r/p for r in roots if (r/p/'SHA256SUMS').is_file()
            and sha256((r/p/'SHA256SUMS').read_bytes()).hexdigest()==pins[p])
assert check_output(['bash',str(folder/'replay.sh'),mode],env=environ).endswith(
    b'Exact two-clock, class-profile, and third-exterior primitive determinant checks.\n')
if mode=='fast':
    import sympy as S
    r,a,z,u,v,d,h,y=S.symbols('r a z u v d h y')
    mu_d=(z-3*a)*(z-a)/3
    assert S.cancel((a*a-z*z-mu_d)/(a-z)-4*z/3)==0
    matrix=S.Matrix([[1,1,1],[1,3,r],[1,9,r*r]])
    t=matrix.inv()*S.Matrix([r,r*r/2,r**3/3])
    expected=[-r*r*(r-9)/(12*(r-1)),r*r/12,r*(r-3)/(3*(r-1))]
    assert all(S.cancel(i-j)==0 for i,j in zip(t,expected))
    assert S.cancel(27*t[1]+r**3*t[2]-r**4/4-r*r*(r-3)**3/(12*(r-1)))==0
    for k, ex in ((0,d*h*(u+v)),(1,2*d*h*u*v*(u+v))):
        M=S.Matrix([[c**k,c**(k+1),g,H] for c,g,H in
                    ((a,d,0),(u,0,h),(v,0,-h),(y,0,0))])
        assert S.factor(M.det().subs(y,u+v)-ex)==0
else:
    from itertools import permutations, product
    def det(m):
        n=len(m)
        val=F(0)
        for p in permutations(range(n)):
            term=(-1)**sum(p[i]>p[j] for i in range(n) for j in range(i+1,n))
            for i,j in enumerate(p): term*=m[i][j]
            val+=term
        return val
    for r in (F(i,3) for i in range(-9,14) if i not in (3,9)):
        M=[[1,1,1],[1,3,r],[1,9,r*r]]
        col=[r,r*r/2,r**3/3]
        t=[det([[col[i] if j==j0 else M[i][j] for j in range(3)]
                for i in range(3)])/det(M) for j0 in range(3)]
        assert t==[-r*r*(r-9)/(12*(r-1)),r*r/12,r*(r-3)/(3*(r-1))]
        assert 27*t[1]+r**3*t[2]-r**4/4==r*r*(r-3)**3/(12*(r-1))
    for a,u,v in product(map(F,range(-2,5)),repeat=3):
        if u!=a:
            assert (a*a-u*u-(u-3*a)*(u-a)/3)/(a-u)==4*u/3
        d=F(-4,3); h=F(7,11); y=u+v
        base=((a,d,0),(u,0,h),(v,0,-h),(y,0,0))
        assert det([[1,c,g,H] for c,g,H in base])==d*h*y
        assert det([[c,c*c,g,H] for c,g,H in base])==2*d*h*u*v*y
print('Exact one-clock three-node residual and two-clock chronology profiles; third-pivot parent rechecked.')
PY
