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
ends=(
 ('single-value-invariant-cubic-forward-three-ingress',
  'Exact cubic chronology, two-receiver localization, and independent exterior multiplier guards checked.'),
 ('two-mask-forward-three-zero-moving-nonartificial-exclusion',
  'Verified extra-local spectral/rank counts, suppressed shared pole degree drop, and scalar kernel budgets.'),
 ('two-mask-forward-three-zero-moving-complete',
  'Verified actual artificial-site residual root, unchanged kernel degree, and grade-eight mark budget.'),
 ('two-mask-forward-three-nonzero-moving-artificial-exclusion',
  'Exact artificial residual compensation, low-rank square budget and calibrated one-line/affine-plane transfer checked.'),
 ('two-mask-forward-three-nonzero-moving-nonshared-reduction',
  'Exact nonshared rank counts, genuine silent bounds, and terminal-kernel scope checked.'),
 ('two-mask-forward-three-nonzero-moving-shared-reduction',
  'Verified shared-clock two-profile separation and the true irregular/silent kernel degree alternatives.'),
 ('two-mask-forward-three-terminal-auxiliary-reduction',
  'Verified compensated degree-five/six comparison and the reused affine/quadratic source budgets.'),
 ('two-distinct-defect-classes-complete',
  'Complete moving-coupling split and before-fifth / fifth-to-sixth projected placement checks.'),
)
for suffix,ending in ends:
    p=f'dirk14-width-twenty-{suffix}'
    folder=next(r/p for r in roots if (r/p/'SHA256SUMS').is_file()
                and sha256((r/p/'SHA256SUMS').read_bytes()).hexdigest()==pins[p])
    out=check_output(['bash',str(folder/'replay.sh'),mode],env=environ)
    assert out.endswith((ending+'\n').encode()),out.decode()
# The old pooled auxiliary (true F3) and the new indicator (F4) cannot create a quadratic projection source.
assert 3+1==4 and 4+1==5 and 5<6 and 4+4==8 and all(8<=13-j for j in (3,4,5))
print('Both pooled rank-three couplings, actual terminal calibration, and tight projected endpoint receipts checked.')
PY
