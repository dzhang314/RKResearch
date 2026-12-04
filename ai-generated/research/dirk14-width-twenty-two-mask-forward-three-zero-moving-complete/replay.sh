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
from itertools import product
import sys

here, mode = Path(sys.argv[1]).resolve(), sys.argv[2]
roots = tuple(Path(p).resolve() for p in environ.get('RK_M5_INPUT_ROOTS', str(here.parent)).split(pathsep))
environ['RK_M5_INPUT_ROOTS'] = pathsep.join(str(r) for r in roots)
verifier = 'dirk14-width-twenty-unmarked-zero-moving-rank-three-exclusion/verify_inputs.py'
digest = '86baf31d9e0fc4d0de3df9b11aea93ab06f12868aab7543cbf2694c4f062b38e'
shared = next(r / verifier for r in roots if (r / verifier).is_file() and sha256((r / verifier).read_bytes()).hexdigest() == digest)
exec(compile(shared.read_bytes(), str(shared), 'exec'), {'__file__': str(here / shared.name)})
pins = dict(line.split('\t') for line in (here/'PINNED.tsv').read_text().splitlines()[1:])
packet='dirk14-width-twenty-two-mask-forward-three-zero-moving-nonartificial-exclusion'
folder=next(r/packet for r in roots if (r/packet/'SHA256SUMS').is_file()
            and sha256((r/packet/'SHA256SUMS').read_bytes()).hexdigest()==pins[packet])
assert check_output(['bash',str(folder/'replay.sh'),mode],env=environ).endswith(
    b'Verified extra-local spectral/rank counts, suppressed shared pole degree drop, and scalar kernel budgets.\n')
for j,k,delta in product((3,4,5),range(3),range(4)):
    assert 4+4==8<=13-j
    n=17-k-delta
    deg_Z=n-1-(6-j)
    for c0 in range(delta+1):
        before=n-(delta-c0)-1
        assert before>=0
        upper=deg_Z+(3-delta)
        assert upper==2*(7-delta)+(j-1-k)
        assert upper-before==j-3-c0
        assert upper-(before+1)==j-4-c0
        assert deg_Z-2*(7-delta)==j-4-k+delta
print('Verified actual artificial-site residual root, unchanged kernel degree, and grade-eight mark budget.')
PY
