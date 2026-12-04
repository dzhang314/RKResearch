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
 ('unmarked-full-eleven-quadratic-support-three',
  'Two refunded proper-pivot primitives have common roots only 0 and 1.'),
 ('unmarked-full-eleven-quadratic-masks',
  'Every nonzero weighted moving coupling pays at least five off-mask head labels: [5, 5, 5, 5]'),
 ('unmarked-three-defect-classes-complete',
  'Exact two-grade multiplier, oriented integral identity and positive square moment forms checked.'),
 ('two-distinct-defect-classes-complete',
  'Complete moving-coupling split and before-fifth / fifth-to-sixth projected placement checks.'),
 ('unmarked-single-defect-clock-many-values-exclusion',
  'True local power Vandermonde, grade-three quotient cap and literal first-exterior equations checked.'),
 ('single-clock-two-values-fourth-four-exclusion',
  'Rechecked literal two-value ingress and both fourth-rank-four structural regimes independently.'),
 ('single-clock-two-values-fourth-three-third-pivot-exclusion',
  'Exact two-clock, class-profile, and third-exterior primitive determinant checks.'),
 ('single-value-invariant-cubic-fourth-three-exclusion',
  'Exact one-clock three-node residual and two-clock chronology profiles; third-pivot parent rechecked.'),
 ('single-value-invariant-cubic-forward-two-exclusion',
  'Both pooled-indicator rank-two coupling transfers and the no-denominator scope verified.'),
 ('single-value-invariant-cubic-forward-three-exclusion',
  'Both pooled rank-three couplings, actual terminal calibration, and tight projected endpoint receipts checked.'),
 ('single-value-two-exterior-pure-clocks-exclusion',
  'Exact two-pivot real cubic clearance and pooled-indicator terminal grade budgets checked.'),
 ('single-value-moving-cubic-square-signature',
  'Both forward moving cubic-square signatures, localized pole budgets, and surviving terminal rank scopes checked.'),
 ('moving-cubic-gaussian-terminal-contrast',
  'Seven unit Gram systems and both terminal-contrast primitives at all 42 ordered Gaussian pairs checked.'),
)
for suffix,ending in ends:
    n=f'dirk14-width-twenty-{suffix}'
    folder=next(r/n for r in roots if (r/n/'SHA256SUMS').is_file()
                and sha256((r/n/'SHA256SUMS').read_bytes()).hexdigest()==pins[n])
    out=check_output(['bash',str(folder/'replay.sh'),mode],env=environ)
    assert out.endswith((ending+'\n').encode()),out.decode()
    print('Replayed scope:',n)
print('All original quadratic-defect, invariant-cubic and moving-cubic alternatives checked in ranks (13,14,20).')
PY
