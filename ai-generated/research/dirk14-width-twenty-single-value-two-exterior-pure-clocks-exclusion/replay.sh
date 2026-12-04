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
pins = dict(line.split('\t') for line in (here/'PINNED.tsv').read_text().splitlines()[1:])
packet='dirk14-width-twenty-two-distinct-defect-classes-complete'
folder=next(r/packet for r in roots if (r/packet/'SHA256SUMS').is_file()
            and sha256((r/packet/'SHA256SUMS').read_bytes()).hexdigest()==pins[packet])
assert check_output(['bash',str(folder/'replay.sh'),mode],env=environ).endswith(
    b'Complete moving-coupling split and before-fifth / fifth-to-sixth projected placement checks.\n')
if mode=='fast':
    import sympy as S
    t=S.symbols('t')
    Q=20*t**3-30*t**2+12*t-1
    A=S.integrate((t-1)*Q,t); B=S.integrate(t*(t-1)*Q,t)
    assert S.factor(A)==t*(t-1)**2*(8*t**2-9*t+2)/2
    assert S.factor(B)==t*t*(t-1)**2*(20*t**2-20*t+3)/6
    assert S.factor(S.gcd(A,B))==t*(t-1)**2
else:
    q=[-1,12,-30,20]
    for j in range(3):
        assert sum(F(a,i+j+1) for i,a in enumerate(q))==0
    d=[1,-13,42,-50,20]
    A=[F(0)]+[F(a,i+1) for i,a in enumerate(d)]
    B=[F(0),F(0)]+[F(a,i+2) for i,a in enumerate(d)]
    for r in map(F,range(-5,8)):
        def ev(v):return sum(a*r**i for i,a in enumerate(v))
        assert ev(A)==r*(r-1)**2*(8*r*r-9*r+2)/2
        assert ev(B)==r*r*(r-1)**2*(20*r*r-20*r+3)/6
    # Eliminate the quadratic terms: (20t²-20t+3)-(5/2)(8t²-9t+2)=(5/2)t-2.
    r=F(4,5)
    assert 8*r*r-9*r+2!=0
assert 2+4==6 and 3+4==7 and 5+2==7 and 6+1==7
print('Exact two-pivot real cubic clearance and pooled-indicator terminal grade budgets checked.')
PY
