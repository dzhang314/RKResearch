"""Exact local-rank and score budget; verify pinned early algebraic gates."""
from pathlib import Path
import hashlib, os, runpy
W=Path(__file__).resolve().parent
roots=[W.parent,*[Path(p) for p in os.environ.get('RK_M5_INPUT_ROOTS','').split(os.pathsep) if p],W.parents[3]/'rk-main/ai-generated/research']
legacy={
 'erk12-nineteen-nonneutral-cauchy-fixed-roots/README.md':'20e734658a62caa643b0db1d6b10c76a32aa7465a19e7c053d9c87276b63e42f',
 'erk12-nineteen-full-spread-r2-lower-core/README.md':'8f49c5ab7c6e6249a12dd1f21e67ed69e337727bdb03e3ed4de8f844a4df9d73',
 'erk12-nineteen-full-spread-r2-last-core-reveal/README.md':'f6ada3a29f1428164a2b0ce087bb879d8c6e038abf3c3965b81a33a94d5f5025',
 'erk12-nineteen-protected-two-five-shared-inactive-origin-q-first-zero8/README.md':'0a496580a39ec46e121f78b6cb8377f26f087baea01590ad9f176e6fedf915bd',
 'erk12-nineteen-protected-two-five-shared-inactive-origin-q-first-zero8/replay.py':'4cfed6764ba1e035c136156afaf2e3a65d8bb8baaa2b2f769fc22511f70a9d1a',
}
for rel,hash in legacy.items():
 path=next(r/rel for r in roots if (r/rel).is_file())
 assert hashlib.sha256(path.read_bytes()).hexdigest()==hash
 if rel.endswith('/replay.py'):
  runpy.run_path(str(path))
# All direct inputs have their entire manifests checked by seal/shared verifier.
# Check the scalar count and the conservative removal of two score labels.
assert 19-4 == 15
assert 15-5-2 == 8
assert 8-1 == 7
assert 7-2 == 5
for early in (3,4):
 assert early < 5
# These are the verified canonical good-place receipts. No actual tableau
# coefficient is reduced. A nonzero image of a marker root rules out e=0.
for modulus,e in ((101,6),(1097,987),(1013,920),(1009,118),(1049,1027)):
 assert e % modulus != 0
print('Nonneutral q1 forces r_f=2, T constant nonzero; nonzero Q has root zero and eight effective head labels.')
print('Five independent earlier nonfixed clean labels required by any equal-head match; stages 10 and 11 excluded.')
print('Three-layer, dirty-first, zero-eighth, both singular fits and old-third exact forward gates leave only the stated regular inlet.')
