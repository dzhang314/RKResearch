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
    a,z,t=S.symbols('a z t')
    T=S.solve(a*t+(z-t)*z-z*z/2,t)[0]
    assert S.cancel(T-z*z/(2*(z-a)))==0
    assert S.cancel(a*a*T/2-a*a*z*z/(4*(z-a)))==0
else:
    for a in range(-5,6):
        for z in range(-5,6):
            if not a or not z or a==z:
                continue
            T=F(z*z,2*(z-a))
            diagonal=z-T
            assert T+diagonal==z and a*T+z*diagonal==F(z*z,2)
            assert F(a*a,2)*T==F(a*a*z*z,4*(z-a))!=0

assert 2+3==5 and 2+4==6
assert 3+2==5 and 4+2==6
assert 6-1>2 and 5-1>2
for t in (-3,-1,1,2,4):
    for u in (-3,-1,1,2,4):
        if t!=u:
            assert t*u*u-u*t*t==t*u*(u-t)!=0
print('Rechecked literal two-value ingress and both fourth-rank-four structural regimes independently.')
PY
