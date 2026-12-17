"""Exact four-moment cut for same-clock fresh raw11/living12."""

from functools import reduce

import sympy as sp


X, p, z = sp.symbols("X p z")
Y = 1 - X
F0 = X*(-1 + 20*X - 120*X**2 + 300*X**3 - 330*X**4 + 132*X**5)
L = Y*(Y-p)**2/4
M = Y**2*(6*Y**2 - 15*p*Y + 10*p**2)/120
IM = Y**3*(2*Y**2 - 6*p*Y + 5*p**2)/240


def J(q):
    return sp.Poly(q, X).integrate().as_expr()


rows = []
for w in ((Y-z)*Y*L, Y*(Y-z)*Y*L, (Y-z)*Y*M, Y*IM):
    entries = [J(w*X**(i+2)).subs(X, 1) for i in range(4)]
    scale = sp.ilcm(*(sp.Poly(e, p, z, domain=sp.QQ).clear_denoms()[0] for e in entries))
    assert int(scale) % 83
    rows.append([sp.expand(e*scale) for e in entries])
B = sp.Matrix(rows)


def minors(mat):
    return [(-1)**i*mat[:, [j for j in range(4) if j != i]].det(method="domain-ge")
            for i in range(4)]


c = minors(B[:3, :])
content = reduce(sp.gcd, c)
assert content == 11*p**2
c = [sp.cancel(k/content) for k in c]
D = sp.Poly(sum(w*k for w, k in zip(rows[3], c)), p, z).primitive()[1].as_expr()
assert sp.Poly(D, p, z).degree_list() == (5, 3)
assert D.subs(z, 0) == -p**3


def columns(c):
    F = sum(k*X**i for i, k in enumerate(c))
    f = X**2*F
    df = sp.diff(f, X)
    cols = [sp.Poly(sp.cancel(k), X) for k in (
        F, X*F, (df+2*c[0]*F0)/X**2, df/X, df, J(f)/X**2
    )]
    return sp.Matrix([[col.nth(i) for col in cols] for i in range(5)])


def remainders(c, convert, entry=lambda t: t):
    A = columns(c).applyfunc(entry)
    n0, n1, n2 = (
        convert(A[:, ids].det(method="domain-ge"))
        for ids in ([0,1,5,3,4], [0,1,2,5,4], [0,1,2,3,5])
    )
    c0,c1,c2,c3 = map(convert,c)
    return (
        c0*n2**2-c2*n0*n2+c3*n0*n1,
        c1*n2**2-c2*n1*n2+c3*(n1**2-n0*n2),
    )


H = 33*z**4 - 66*z**3 + 45*z**2 - 12*z + 1
r0,r1 = remainders(c, lambda k: sp.Poly(k, p, z, domain=sp.QQ))
guard = sp.Poly(z**16*H**33, z, domain=sp.QQ)
proj = [sp.Poly(sp.resultant(D, r.as_expr(), p), z, domain=sp.QQ).exquo(guard)
        for r in (r0,r1)]
assert tuple(r.degree() for r in proj) == (114,114)
assert sp.gcd(*proj).degree() == 0
good = [sp.Poly(r.clear_denoms()[1].primitive()[1].as_expr(), z, modulus=19)
        for r in proj]
assert tuple(r.degree() for r in good) == (114,114)
assert sp.gcd(*good).degree() == 0
print(19, (114,114), 0)

q = 83
grid = [k for k in range(q) if int(H.subs(z,k)) % q == 0]
assert grid == [4,20,64,80] and all(int(sp.diff(H,z).subs(z,k)) % q for k in grid)
assert int(sp.Poly(H,z).LC()) % q


def P(q0):
    return sp.Poly(q0, p, modulus=q)


def entry(f):
    terms = sp.Poly(f,p,domain=sp.QQ).terms()
    return sp.Poly.from_dict({
        m: int(k.p) * pow(int(k.q), -1, q) % q for m,k in terms
    }, p, modulus=q).as_expr()


degrees = []
for k in grid:
    ds = P(D.subs(z,k))
    assert ds.degree() == 5
    matrix = B[[0,1,3],:].subs(z,k).applyfunc(entry)
    p0,p1 = remainders([entry(t) for t in minors(matrix)], P, entry)
    degrees.append(reduce(sp.gcd, (ds,p0,p1)).degree())
assert degrees == [0,0,0,0]
print(q, grid, degrees)
