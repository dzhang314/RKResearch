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
# The unchanged shared verifier intentionally resolves this join's local pin tables.
exec(compile(shared.read_bytes(), str(shared), 'exec'), {'__file__': str(here / shared.name)})
pins = dict(line.split('\t') for line in (here/'PINNED.tsv').read_text().splitlines()[1:])
coverage = {}
prefix = 'dirk14-width-twenty-unmarked-zero-moving-'
for ranks, name in [((0,1),'cubic-locality-low-rank'), ((2,),'rank-two-exclusion'),
                    ((3,),'rank-three-exclusion'), ((4,),'rank-four-exclusion')]:
    packet = prefix+name
    folder = next(r/packet for r in roots if (r/packet/'SHA256SUMS').is_file()
                  and sha256((r/packet/'SHA256SUMS').read_bytes()).hexdigest()==pins[packet])
    assert check_output(['bash', str(folder/'replay.sh'), mode], env=environ) == (folder/'replay.txt').read_bytes()
    for k in ranks:
        assert k not in coverage
        coverage[k] = packet
    print('Matched prior exact replay:', packet)
assert set(coverage)==set(range(5))
print('The named zero-moving chart has five covered reverse dimensions; combined chart also pins the nonzero-moving exit.')
PY
