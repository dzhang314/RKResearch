#!/usr/bin/env python3
"""Exact original inverse zero-head moment gate through the fourth ordinal."""
from fractions import Fraction as F
from itertools import permutations
from sys import argv

mode = argv[1]
assert mode in ("fast", "direct")
# (R polynomial degree, U allowed) for true anchored primitive errors.
d = {1: (0, False), 2: (0, False), 3: (0, False), 4: (1, False),
     5: (2, True), 6: (3, True)}
adv = {0: (1, False), 1: (2, True)}
for m in (3, 4):
    needed = ((d[m][0] + 1, d[m][1]), d[m+1], d[m+1], adv[d[m][0]])
    assert max(deg for deg, u in needed) == m-2
    assert any(u for deg, u in needed) == (m == 4)
    scalar_degree = 1 + 2*(m-1) if m == 3 else m+(m-2)
    assert scalar_degree <= 6
print("True zero-head third/fourth commutator caps and six-degree quadrature budget verified.")

def ev(poly, x):
    r = F(0)
    for c in reversed(poly):
        r = r*x+c
    return r

def determinant(a):
    return sum((-1)**sum(p[i]>p[j] for i in range(len(p)) for j in range(i+1,len(p)))
               * prod(a[i][p[i]] for i in range(len(p)))
               for p in permutations(range(len(a))))

def prod(vs):
    r = F(1)
    for v in vs:
        r *= v
    return r

q = [F(-4,35),F(6,7),F(-12,7),F(1)]
g = [[F(1,i+j+2) for j in range(3)] for i in range(3)]
assert determinant(g) > 0
if mode == "fast":
    rows = [g[i] + [-F(1,i+5)] for i in range(3)]
    for i in range(3):
        row = rows[i]
        div = row[i]
        assert div
        rows[i] = [v/div for v in row]
        for j in range(3):
            if j != i:
                f = rows[j][i]
                rows[j] = [a-f*b for a,b in zip(rows[j], rows[i], strict=True)]
    assert [row[-1] for row in rows] == q[:3]
else:
    for i in range(3):
        # Direct antiderivative of X^(i+1)Q(X) at 1 minus its value at 0.
        antiderivative = [F(0)]*(i+2)+[c/F(i+k+2) for k,c in enumerate(q)]
        assert ev(antiderivative,F(1))-ev(antiderivative,F(0)) == 0

e1,e2,e3 = -q[2],q[1],-q[0]
if mode == "fast":
    u = e1-6*e3/e2
    assert u == F(32,35) and ev(q,u) == F(4,6125)
else:
    # Scale the contact equation by 35; it gives 30*u=192/7.
    assert 35*e2 == 30 and 35*(e1*e2-6*e3) == F(192,7)
    n,b=32,35
    assert 35*n**3-60*n*n*b+30*n*b*b-4*b**3 == (35*b**3)*F(4,6125)
print("Fourth weighted-label hull and third contact imply u/A=32/35 but Q(u)/A^3=4/6125.")
