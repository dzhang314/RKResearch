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
packet='dirk14-width-twenty-two-mask-forward-three-nonzero-moving-nonshared-reduction'
folder=next(r/packet for r in roots if (r/packet/'SHA256SUMS').is_file()
            and sha256((r/packet/'SHA256SUMS').read_bytes()).hexdigest()==pins[packet])
assert check_output(['bash',str(folder/'replay.sh'),mode],env=environ).endswith(
    b'Exact nonshared rank counts, genuine silent bounds, and terminal-kernel scope checked.\n')
for a,b,u,v in product(range(-2,3),repeat=4):
    if not (a and b) or (a,u)==(b,v):
        continue
    assert a*b*(b-a)==a*b*b-b*a*a
    assert a*b*(v-u)==a*b*v-b*a*u
    assert a*b*(b-a) or a*b*(v-u)
for k,delta in product(range(1,4),range(4)):
    for t in range(k):
        assert delta-t>delta-k
        assert delta-1-t>=delta-k
        if t<=k-2:
            assert delta-1-t>delta-k
            assert delta-t>delta-k+1
print('Verified shared-clock two-profile separation and the true irregular/silent kernel degree alternatives.')
PY
