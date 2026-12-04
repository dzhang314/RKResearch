"""Exact fixed primitives and the free-clock filter; no numerical root ordering needed."""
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
    i1, i2 = [J((p*T**m).c, e) for m in (1, 2)]
    direct = J((T*(T-a)*p).c, e)
    assert direct == i2 - a*i1 and direct != K(0)
    assert i1 and i2
    sigma = i2 / i1
    assert all(sigma != r for r in (K(0), K(1), *roots))
    print("fixed-field root IDs e=%s a=%s: required direct primitive nonzero; "
          "single-canonical-amplitude raw ratio off all seven Lobatto nodes" % (ie, ia))
print("20/20 chronological root orders pass in the exact degree-eight splitting field")
