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
pins=dict(line.split('\t') for line in (here/'PINNED.tsv').read_text().splitlines()[1:])
for p,ending in (
 ('dirk14-width-twenty-single-value-invariant-cubic-fourth-three-exclusion',
  'Exact one-clock three-node residual and two-clock chronology profiles; third-pivot parent rechecked.'),
 ('dirk14-width-twenty-two-mask-forward-two-all-moving-exclusion',
  'Earned all-coupling square bounds, terminal charge, three simple roots, and exact two-local moving bands checked.')):
    folder=next(r/p for r in roots if (r/p/'SHA256SUMS').is_file()
                and sha256((r/p/'SHA256SUMS').read_bytes()).hexdigest()==pins[p])
    out=check_output(['bash',str(folder/'replay.sh'),mode],env=environ)
    assert out.endswith((ending+'\n').encode()),out.decode()
if mode=='fast':
    assert 20-(2+7+7)==4>2
    assert min(6-d for d in (3,4))==2
    assert all((delta-k)-(4-5-k+delta)==1 for delta in range(5) for k in range(3))
else:
    for varying in range(8):
        local_ranks=2+(7-varying)+2*varying
        assert 20-local_ranks>=4
    for delta in range(5):
        for k in range(3):
            cap=4-5-k+delta
            good=max(0,delta-k)
            assert good>cap
    assert 6-3>=2 and 6-4>=2
print('Both pooled-indicator rank-two coupling transfers and the no-denominator scope verified.')
PY
