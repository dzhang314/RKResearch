#!/usr/bin/env python3
"""Exact raw-resultant replay for the two scoped weak ERK16 systems."""
import hashlib
import itertools
import math
import sympy as s

x, a, u, b, c = s.symbols("X a u b c")
j_data = (-8, 252, -2520, 11550, -27720, 36036, -24024, 6435)
d_data = (1, -27, 225, -825, 1485, -1287, 429)
j = sum(v*x**i for i, v in enumerate(j_data))
d = sum(v*x**i for i, v in enumerate(d_data))

for k in range(7):
    assert sum(s.Rational(v, i+k+2) for i, v in enumerate(j_data)) == 0
for k in range(6):
    assert sum(s.Rational(v, (i+k+2)*(i+k+3)) for i, v in enumerate(d_data)) == 0
assert math.gcd(6435, math.factorial(16)) == 6435
assert math.gcd(429, math.factorial(16)) == 429
print("fixed global moments 7 and 6, unit leading coefficients")

local3 = (s.Rational(1,5)+u/4+b/3+c/2, s.Rational(1,6)+u/5+b/4+c/3)
local2 = (s.Rational(1,4)+b/3+c/2, s.Rational(1,5)+b/4+c/3)
sol3 = s.solve(local3, (b,c))
sol2 = s.solve(local2, (b,c))
assert s.expand(sol3[b] + s.Rational(6,5)*(u+1)) == 0
assert s.expand(sol3[c] - (3*u+4)/10) == 0
assert sol2 == {b:-s.Rational(6,5), c:s.Rational(3,10)}
def determinant(eq):
    return s.Matrix([[e.diff(z) for z in (b,c)] for e in eq]).det()
assert determinant(local3) == -s.Rational(1,72)
assert determinant(local2) == -s.Rational(1,72)

def rows(f, g, count, params):
    rr = s.Poly(s.rem(f,g,x),x)
    made = []
    for i in range(count):
        scale, r = s.Poly(rr.nth(i), *params, domain=s.QQ).clear_denoms(convert=True)
        assert r.domain == s.ZZ
        assert s.expand(r.as_expr() - scale*rr.nth(i)) == 0
        made.append((int(scale), r.as_expr()))
    return made

def signature(v):
    return hashlib.sha256(str(int(v)).encode("ascii")).hexdigest()

q3 = x**3+a*u*x**2+a**2*sol3[b]*x+a**3*sol3[c]
rr3 = rows(j, q3, 3, (u,a))
assert [p[0] for p in rr3] == [50,100,50]
N3 = []
degrees = []
for i,k in itertools.combinations(range(3),2):
    t = s.resultant(rr3[i][1],rr3[k][1],u)
    degrees.append(s.degree(t,a))
    n = abs(int(s.resultant(j.subs(x,a),t,a)))
    assert n != 0
    N3.append(n)
assert degrees == [65,60,55]
assert math.gcd(*N3) == 2**179*3**118*5**44*11**60*13**50
print("weak-four cubic resultant degrees:", *degrees)
for i,n in enumerate(N3,1):
    print("weak-four raw norm",i,"digits",len(str(n)),"SHA256",signature(n))
print("weak-four gcd 2^179 3^118 5^44 11^60 13^50")

q2 = x**2 + a*sol2[b]*x + a**2*sol2[c]
rr2 = rows(d, q2, 2, (a,))
assert [p[0] for p in rr2] == [25000,12500]
N2 = [abs(int(s.resultant(d.subs(x,a),r,a))) for _,r in rr2]
assert all(N2)
assert math.gcd(*N2) == 3**6*11**4*13**2
for i,n in enumerate(N2,1):
    print("weak-five raw norm",i,"digits",len(str(n)),"SHA256",signature(n))
print("weak-five gcd 3^6 11^4 13^2")
print("OK: two low-degree scalar packets excluded over every 16!-paid field")
