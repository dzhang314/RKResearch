"""Exact four-moment cut for the genuine maximal-nine repeated checkpoint."""

from functools import reduce
from itertools import combinations, permutations
from math import prod

import sympy as sp


X, p, z = sp.symbols("X p z")
Y = 1 - X
F0 = X*(-1 + 20*X - 120*X**2 + 300*X**3 - 330*X**4 + 132*X**5)
H = 99*p**4 - 165*p**3 + 90*p**2 - 18*p + 1
h = sp.Poly(H, p, domain=sp.QQ)


def J(q):
    return sp.Poly(q, X).integrate().as_expr()


def P(q):
    return sp.Poly(q, p, domain=sp.QQ)


assert all(J(X**i*X*(1-X)**3*H.subs(p, X)).subs(X, 1) == 0 for i in range(4))
assert sp.gcd(h, h.diff()).degree() == 0
densities = [Y**i*Y*(Y-p)*(Y-z) for i in range(3)]
densities.append(Y**3*(6*Y**2 - 15*p*Y + 10*p**2)/120)
rows = []
for w in densities:
    entries = [J(w*X**(i+3)/(i+3)).subs(X, 1) for i in range(4)]
    scale = sp.ilcm(*(sp.Poly(e, p, z, domain=sp.QQ).clear_denoms()[0] for e in entries))
    assert int(scale) % 73
    rows.append([sp.expand(e*scale) for e in entries])
M = sp.Matrix(rows)


def minors(mat):
    return [(-1)**i*mat[:, [j for j in range(4) if j != i]].det(method="domain-ge")
            for i in range(4)]


c = minors(M[:3, :])
content = reduce(sp.gcd, c)
assert content == 120
c = [sp.cancel(q/content) for q in c]
D = sp.Poly(sum(w*q for w, q in zip(rows[3], c)), p, z).primitive()[1].as_expr()
Dz = sp.Poly(D, z)
assert Dz.degree() == 3 and sp.gcd(P(Dz.LC()), h).degree() == 0
H_div = sp.div(H.subs(p, z), z-p, z)[0]
special = sp.Poly(99*D-Dz.LC()*H_div, z)
assert all(P(q).rem(h).is_zero for q in special.all_coeffs())


def matrix(c, integral=J):
    F = sum(q*X**i for i, q in enumerate(c))
    f = X**2*F
    df = sp.diff(f, X)
    cols = [sp.Poly(sp.cancel(q), X) for q in (
        F, X*F, (df+2*c[0]*F0)/X**2, df/X, df, integral(f)/X**2
    )]
    return sp.Matrix([[col.nth(i) for col in cols] for i in range(5)])


indices = ([0, 1, 2, 3, 4], [0, 1, 5, 3, 4], [0, 1, 2, 5, 4], [0, 1, 2, 3, 5])


def remainder(c, n0, n1, n2):
    c0, c1, c2, c3 = c
    return (
        c0*n2**2-c2*n0*n2+c3*n0*n1,
        c1*n2**2-c2*n1*n2+c3*(n1**2-n0*n2),
    )


A = matrix(c)
d, n0, n1, n2 = (sp.Poly(A[:, i].det(method="domain-ge"), p, z, domain=sp.QQ)
                 for i in indices)
r0, r1 = remainder([sp.Poly(q, p, z, domain=sp.QQ) for q in c], n0, n1, n2)
assert tuple(q.degree(z) for q in (d, n0, r0, r1)) == (15, 15, 33, 33)
proj = [
    P(sp.resultant(D, q.as_expr(), z)).exquo(P(p)**m*h**k)
    for q, m, k in ((d, 6, 15), (n0, 6, 15), (r0, 12, 33), (r1, 12, 33))
]
degrees = tuple(q.degree() for q in proj)
assert degrees == (51, 51, 114, 114)
assert sp.gcd(*proj[:2]).degree() == sp.gcd(*proj[2:]).degree() == 0


def at17(q):
    return sp.Poly(q.clear_denoms()[1].primitive()[1].as_expr(), p, modulus=17)


good = [at17(q) for q in proj]
assert tuple(q.degree() for q in good) == degrees
assert sp.gcd(*good[:2]).degree() == sp.gcd(*good[2:]).degree() == 0
print(17, degrees, (0, 0))

q = 73
grid = [a for a in range(q) if int(H.subs(p, a)) % q == 0]
assert grid == [24, 36, 47, 65] and all(int(sp.diff(H,p).subs(p,a)) % q for a in grid)


def J73(f):
    pol = sp.Poly(f, X)
    return sum(int(pol.nth(i))*pow(i+1, -1, q)*X**(i+1)
               for i in range(pol.degree()+1))


records = []
for a, b in permutations(grid, 2):
    mat = M.subs({p: a, z: b}).applyfunc(lambda t: int(t) % q)
    assert int(mat.det()) % q == 0
    choices = [tuple(int(k) % q for k in minors(mat[list(ids), :]))
               for ids in combinations(range(4), 3)]
    v = next(row for row in choices if any(row))
    assert v[3]
    mat = matrix(v, J73)
    dd, n0, n1, n2 = [int(mat[:, ids].det()) % q for ids in indices]
    assert dd
    pair = [k % q for k in remainder(v, n0, n1, n2)]
    records.append((dd, next(k for k in pair if k)))

res = tuple(prod(col) % q for col in zip(*records))
assert len(records) == 12 and res == (12, 66)
print(q, len(records), res)
