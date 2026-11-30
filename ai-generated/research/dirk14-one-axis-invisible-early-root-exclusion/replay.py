#!/usr/bin/env python3
"""Independent exact rational primitive and rank-one repair identities."""
from fractions import Fraction as F
from itertools import product
p = [F(-5,3), F(-1,2), F(0), F(2,7), F(3,2), F(17,4)]
checks = 0
for g,a,u in product(p, repeat=3):
    if a == 0: continue
    r0,ra = g*(1-u/a),g*u/a
    assert r0+ra == g
    assert ra*a == g*u
    assert ra*a*a-g*u*u == g*u*(a-u)
    assert a**3/3-a*a*a/2 == -a**3/6
    for m in range(3):
        assert (a**3/6)*a**m == (a**(m+2)/6)*a
    checks += 1
print(f"PASS: {checks} exact rational repairs, including signed and zero coefficients")
