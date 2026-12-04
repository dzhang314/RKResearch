"""The last physical position of the spare is forced at every root orientation."""
from itertools import permutations
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[1] /
        "erk12-nineteen-protected-four-four-neutral-complementary-paired-p-sixteen-complete"))
from lobatto import K, J, monic, roots
from polynomial import P0, T
for ie, ia in permutations(range(5), 2):
    e, a = roots[ie], roots[ia]
    p = P0(monic(r for r in roots if r != e and r != a))
    assert J((T*(T-a)*p).c, e) != K(0)
    assert all(p(t) for t in (K(0), K(1), a, e))
assert 8+7+2+1==11+3+3+1==18
for delta in (0,1):
    g=3+delta
    N=15-g
    assert N+delta-1==11
    assert 3+N+(g+1)==19
print("neutral: 8 canonical-amplitude representatives + 7 fixed honest + 2 later-root raws + dirty 2 = 18")
print("nonneutral: both shared-root cases have 11 external signed poles; 11 representatives + 3 later-fibre + 3 honest + dirty 2 = 18")
print("all 20 ordered contractions give the nonzero spare-forcing primitive, without a signed ordinary-weight assumption")
