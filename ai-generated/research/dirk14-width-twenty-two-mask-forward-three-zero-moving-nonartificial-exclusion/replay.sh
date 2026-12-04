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
for packet in ('dirk14-width-twenty-unmarked-zero-moving-cubic-locality-low-rank',
               'dirk14-width-twenty-unmarked-zero-moving-rank-two-exclusion'):
    folder=next(r/packet for r in roots if (r/packet/'SHA256SUMS').is_file()
                and sha256((r/packet/'SHA256SUMS').read_bytes()).hexdigest()==pins[packet])
    assert check_output(['bash',str(folder/'replay.sh'),mode],env=environ)==(folder/'replay.txt').read_bytes()
    print('Reused exact receipt:',packet)
for k,delta,e in product(range(3),range(4),range(2)):
    for c0 in range(delta+1):
        n=18-k-(delta-c0)-e-c0-(1-e)
        assert n==17-k-delta
        for l in range(min(1-e,delta-c0)+1):
            for j in (3,4,5):
                zdeg=n-1-(6-j)
                off=n-(delta-c0)+l
                assert zdeg+3-delta-off==j-4-c0-l
                assert zdeg-2*(7-delta)==j-4-k+delta
                if j==3:
                    assert max(0,delta-k)>j-4-k+delta
                elif k==2:
                    for s0 in range(min(2-c0-l,delta-c0-l)+1):
                        h=c0+l+s0
                        residual=max(0,j-3-h)
                        kernel=max(0,j-3+h-2)
                        if h==0: assert kernel==0 and residual==j-3
                        if h==1 and j==4: assert residual==kernel==0
                        if h==2: assert residual==0 and kernel==j-3
print('Verified extra-local spectral/rank counts, suppressed shared pole degree drop, and scalar kernel budgets.')
PY
