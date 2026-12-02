#!/usr/bin/env python3
"""Rational local moment illustration for the zero-clock re-anchor."""
from fractions import Fraction as F


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def exercise(u, b, expected_moments):
    n = len(u)
    assert u[0] == 0 and b[-1] != 0
    j = next(i for i in range(1, n-1) if u[i] != 0)
    m0, m1, m2 = (dot(b, [x**p for x in u]) for p in range(3))
    assert (bool(m1), bool(m2)) == expected_moments
    if m1:
        w, mass = m2/m1, m1*m1/m2
    else:
        w, mass = u[j], F(0)
    nu = F(11, 17)
    S = [[F(i == k) for k in range(n)] for i in range(n)]
    S[j][0], S[j][j] = 1-w/u[j], w/u[j]
    bn = [F(0)]*n
    bn[0], bn[j], bn[-1] = m0-mass-nu, mass, nu
    S[-1] = [(b[k]-bn[0]*(k==0)-mass*S[j][k])/nu for k in range(n)]
    assert all(sum(r) == 1 for r in S)
    assert all(S[i][i] and all(x == 0 for x in S[i][i+1:]) for i in range(n))
    assert [dot(bn, col) for col in zip(*S)] == b
    un = [dot(row, u) for row in S]
    assert un[0] == un[-1] == 0 and un[j] != 0
    assert [dot(bn, [x**p for x in un]) for p in range(3)] == [m0,m1,m2]
    if n == 4:
        l = next(i for i in range(1, 3) if i != j)
        assert bn[l] == 0 and (l > j or un[l] == 0)
    cov = [x*x-dot(r, [y*y for y in u]) for x, r in zip(un, S)]
    assert dot(bn, cov) == 0


exercise(list(map(F, [0,2,5])), [F(1,3),-F(1,4),F(2,7)], (True,True))
exercise(list(map(F, [0,0,2,5])), [F(1,3),F(1,8),-F(1,4),F(2,7)], (True,True))
exercise(list(map(F, [0,2,3,5])), [F(1,3),F(1,8),-F(1,4),F(2,7)], (True,True))
exercise(list(map(F, [0,1,2,3])), list(map(F, [-1,3,-3,1])), (False,False))
print("EXACT: 4 zero-clock re-anchors, both moment branches and both raw positions")
