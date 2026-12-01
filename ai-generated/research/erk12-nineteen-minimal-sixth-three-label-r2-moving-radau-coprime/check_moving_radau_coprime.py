#!/usr/bin/env python3
"""Exact moving-kernel rank gate; no numerical roots or Floats."""
import sympy as s

X, theta, a = s.symbols("X theta a")
M = s.Matrix(6, 6, lambda i, j: s.Rational(1, i+j+2))
K = (s.Matrix([[X**i for i in range(6)]]) * M.inv()
     * s.Matrix([theta**i for i in range(6)]))[0]
scale, Dpoly = s.Poly(K, X, theta).primitive()
assert scale == 42 and Dpoly.degree_list() == (5, 5)
D = Dpoly.as_expr()
lead = s.Poly(D, X).LC()
assert s.expand(lead - 132*(462*theta**5-1260*theta**4+1260*theta**3
                            -560*theta**2+105*theta-6)) == 0
D1, D2 = s.diff(D, X), s.diff(D, X, 2)
cols = [s.Poly(s.prem(X**(k+1)*D2 + (2-k)*X**k*D1, D, X), X)
        for k in range(3)]
assert all(g.degree() <= 4 for g in cols)
mat = s.Matrix([[g.nth(i) for g in cols] for i in range(5)])
minors = []
for rows in [(0, 1, 2), (0, 1, 3)]:
    m = s.Poly(mat[list(rows), :].det(method="domain-ge"), theta)
    q, r = m.div(s.Poly(lead**2, theta))
    assert r.is_zero
    _, q = q.primitive()
    assert q.degree() == 20
    minors.append(q)

A = [5, 4, -2, 3, -4, 0, 6, 5, 6, -1, 5, 2, -6, 2, -5, 0, -4, 2, -4, 6, 5]
B = [4, 0, 6, 4, -2, 2, -6, -3, 3, 6, -5, 3, 6, -5, -3, 2, 2, 4, 5, 0, 6]
L = [6, 4, 2, -2, -3, 2, 1, 5, -4, -1, -4, 5, 2, 4, -6, 4, 1, 1, 5, 5]
R = [-1, 2, -2, -4, -6, 5, -4, 3, 1, -4, 1, 6, -1, 2, 3, -5, 4, 3, 6, -4]


def fp(xs):
    return s.Poly.from_list(xs, gens=theta, modulus=13)


Ar, Br = [s.Poly(m.as_expr(), theta, modulus=13) for m in minors]
assert (Ar.degree(), Br.degree()) == (20, 20)
assert (Ar, Br) == (fp(A), fp(B))
assert fp(L)*Ar+fp(R)*Br == s.Poly(1, theta, modulus=13)
assert s.gcd(*minors).degree() == 0

ds = s.symbols("d0:6")
d = sum(x*X**j for j, x in enumerate(ds))
V = (d-ds[0]).expand()/X+s.diff(d, X)
rem = s.Poly(s.expand((X-a)*V-6*d), X)
assert rem.degree() <= 4
assert rem.nth(4) == -ds[4]-6*a*ds[5]
assert rem.nth(3) == -2*ds[3]-5*a*ds[4]
xi = s.symbols("x0:5")
total = sum(xi)
pairs = sum(xi[i]*xi[j] for i in range(5) for j in range(i+1, 5))
assert s.expand(12*pairs-5*total**2-(total**2-6*sum(x*x for x in xi))) == 0
print("moving Radau grid: exact degree-20 minor quotients; guarded mod-13 Bezout PASS")
