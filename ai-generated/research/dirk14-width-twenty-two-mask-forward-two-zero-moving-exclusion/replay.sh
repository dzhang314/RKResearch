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
packet='dirk14-width-twenty-unmarked-zero-moving-cubic-locality-low-rank'
folder=next(r/packet for r in roots if (r/packet/'SHA256SUMS').is_file()
            and sha256((r/packet/'SHA256SUMS').read_bytes()).hexdigest()==pins[packet])
assert check_output(['bash',str(folder/'replay.sh'), mode],env=environ)==(folder/'replay.txt').read_bytes()
for j,k,delta in product((3,4),range(3),range(5)):
    mark_budget=[min(max(4,3+a)+max(4,3+l-a) for a in range(l+1)) for l in range(8-j)]
    assert mark_budget==([8,8,8,9,10] if j==3 else [8,8,8,9])
    assert max(mark_budget)==13-j
    n=18-k-delta
    s=n-1-(8-j)
    assert s==9-k-delta+j
    assert s+(4-delta)==2*(7-delta)+(j-1-k)==13-k-2*delta+j
    assert (10-delta)+(6-k)==n-2
    for c0 in range(delta+1):
        off=n-(delta-c0)
        assert s+(4-delta)-off==j-5-c0<0
    cap=s-2*(7-delta)
    assert cap==j-5-k+delta
    if j==3 or k==2:
        for skipped in range(min(k,delta)+1):
            assert delta-skipped>cap
print('Verified upgraded square grades, cancelled-pole interpolation budgets, and strict local rank-two inequality.')
PY
