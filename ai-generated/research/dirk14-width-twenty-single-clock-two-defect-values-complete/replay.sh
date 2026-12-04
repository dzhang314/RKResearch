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
import sys

here, mode = Path(sys.argv[1]).resolve(), sys.argv[2]
roots = tuple(Path(p).resolve() for p in environ.get('RK_M5_INPUT_ROOTS', str(here.parent)).split(pathsep))
environ['RK_M5_INPUT_ROOTS'] = pathsep.join(str(r) for r in roots)
verifier = 'dirk14-width-twenty-unmarked-zero-moving-rank-three-exclusion/verify_inputs.py'
digest = '86baf31d9e0fc4d0de3df9b11aea93ab06f12868aab7543cbf2694c4f062b38e'
shared = next(r / verifier for r in roots if (r / verifier).is_file() and sha256((r / verifier).read_bytes()).hexdigest() == digest)
exec(compile(shared.read_bytes(), str(shared), 'exec'), {'__file__': str(here / shared.name)})
pins = dict(line.split('\t') for line in (here/'PINNED.tsv').read_text().splitlines()[1:])
for packet, ending in (
 ('dirk14-width-twenty-single-clock-two-values-fourth-three-exclusion','Exact original two-clock scalar formulas and Gaussian quadratic/cubic incompatibility checked.'),
 ('dirk14-width-twenty-two-distinct-defect-classes-complete','Complete moving-coupling split and before-fifth / fifth-to-sixth projected placement checks.')):
    folder=next(r/packet for r in roots if (r/packet/'SHA256SUMS').is_file()
                and sha256((r/packet/'SHA256SUMS').read_bytes()).hexdigest()==pins[packet])
    assert check_output(['bash',str(folder/'replay.sh'),mode],env=environ).endswith((ending+'\n').encode())
    print('Reused exact structural endpoint:',packet)
assert 2+3==5 and 2+4==6
assert 4+2==6 and 4+2+1==7
for t in (-3,-1,1,2,4):
    for u in (-3,-1,1,2,4):
        if t!=u:
            assert t*u*u-u*t*t==t*u*(u-t)!=0
print('Checked both genuine grade-four clearance budgets and the two separate indicator directions.')
PY
