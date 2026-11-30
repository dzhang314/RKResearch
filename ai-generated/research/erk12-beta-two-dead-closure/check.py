"""Exact dependencies and the nine-site barycentric degree certificates."""
from fractions import Fraction as Q
from math import prod
from pathlib import Path
import runpy
import sys

base = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(base/'erk12-beta-thirteen-paid-dormant'))
from head13 import structural_head

structural_head()
identities = runpy.run_path(str(base/'erk12-beta-first-dead-closure'/'check.py'))
J, q0, ell, mul = (identities[k] for k in ('J','q0','ell','mul'))
assert all(ell([0]*j+J) == 0 for j in range(1,6))
assert ell(mul(J,J)) == q0*J[0]**2
x = [Q(k, 11) for k in range(1,10)]
dual = [1/prod(t-u for u in x if u != t) for t in x]
mom = [sum(w*t**j for t,w in zip(x,dual,strict=True)) for j in range(12)]
assert mom[:9] == [0]*8+[1]
for m in (3,4):
    # On polynomial coefficients of degrees 8,7,...,9-m, the
    # m barycentric moments are triangular with the same pivot 1.
    z = [[mom[i+8-k] for k in range(m)] for i in range(m)]
    assert all(z[i][i] == 1 for i in range(m))
    assert all(z[i][k] == 0 for i in range(m) for k in range(i+1,m))
print('Exact 9-site dual echelon: pure degree 7, h degree ≤4, and D degree ≤5.')
