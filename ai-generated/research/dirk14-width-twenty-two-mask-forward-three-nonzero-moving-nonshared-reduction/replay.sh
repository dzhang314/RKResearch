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
for packet in ('dirk14-width-twenty-unmarked-three-masks-two-local-direction-principle',
               'dirk14-width-twenty-unmarked-three-masks-two-local-repeat-transfer',
               'dirk14-width-twenty-unmarked-three-masks-singleton-rank-three-refunded',
               'dirk14-width-twenty-unmarked-three-masks-pole-interleaving'):
    folder=next(r/packet for r in roots if (r/packet/'SHA256SUMS').is_file()
                and sha256((r/packet/'SHA256SUMS').read_bytes()).hexdigest()==pins[packet])
    assert check_output(['bash',str(folder/'replay.sh'),mode],env=environ)==(folder/'replay.txt').read_bytes()
    print('Reused exact receipt:',packet)
for k,delta,e,j in product(range(4),range(4),range(2),(3,4,5)):
    n=18-k-delta-e-(1-e)
    z=n-1-(6-j)
    assert n==17-k-delta and z-2*(7-delta)==j-4-k+delta
    for c0 in range(delta+1):
        assert z+3-delta-(n-(delta-c0))==j-4-c0
for k,delta in product((2,3),range(4)):
    for t in range(k-1):
        assert delta-1-t>delta-k
        assert delta-t>delta-k+1
assert max(20-e-2 for e in range(16,21))==2
assert all(3-t<=2 for t in (1,2))
print('Exact nonshared rank counts, genuine silent bounds, and terminal-kernel scope checked.')
PY
