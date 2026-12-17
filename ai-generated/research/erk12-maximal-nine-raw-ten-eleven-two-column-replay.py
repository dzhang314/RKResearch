"""Exact two-column primitive for the maximal-nine raw10/raw11 case."""

from functools import reduce

import sympy as sp


X, p, a = sp.symbols("X p a")
Y = 1 - X
F0 = X*(-1 + 20*X - 120*X**2 + 300*X**3 - 330*X**4 + 132*X**5)
W = Y**2*(Y-p)**2/4
B = Y**3*(6*Y**2-15*p*Y+10*p**2)/120
C = Y**4*(2*Y**2-6*p*Y+5*p**2)/240


def J(q):
    return sp.Poly(q, X).integrate().as_expr()


rows = []
for w in ((X-a)*W-B, (X-a)*Y*W-Y*B+C, (X-a)*B-C):
    vals = [J(w*X**(i+2)).subs(X, 1) for i in range(4)]
    scale = sp.ilcm(*(sp.Poly(k, a, p, domain=sp.QQ).clear_denoms()[0] for k in vals))
    assert int(scale) % 73
    rows.append([sp.expand(k*scale) for k in vals])
rows.append([a**i for i in range(4)])
M = sp.Matrix(rows)


def minors(mat):
    return [(-1)**i*mat[:, [j for j in range(4) if j != i]].det(method="domain-ge")
            for i in range(4)]


c = minors(M[:3,:])
content = reduce(sp.gcd, c)
assert content == 440*p**2
c = [sp.cancel(k/content) for k in c]
D = sp.Poly(sum(k*a**i for i,k in enumerate(c)), a, p,
            domain=sp.QQ).clear_denoms()[1].primitive()[1]
assert D.degree_list() == (6, 3)


def constraints(c, a, convert, entry=lambda t: t):
    f = X**2*sum(k*X**i for i,k in enumerate(c))
    df = sp.diff(f,X)
    cols = [sp.Poly(sp.cancel(k), X) for k in (
        ((X-a)*df-2*a*c[0]*F0)/X**2, (X-a)*df/X,
        (J(f)-(X-a)*f)/X**2
    )]
    B = sp.Matrix([[entry(col.nth(i)) for col in cols] for i in range(5)])
    return [convert(B[list(ids),:].det(method="domain-ge"))
            for ids in ((0,1,2),(0,1,3))]


H = 99*a**4-165*a**3+90*a**2-18*a+1
forms = constraints(c, a, lambda k: sp.Poly(k,a,p,domain=sp.QQ))
guard = sp.Poly(a**6*H**9, a, domain=sp.QQ)
proj = [sp.Poly(sp.resultant(D.as_expr(), k.as_expr(), p), a,
                domain=sp.QQ).exquo(guard) for k in forms]
assert tuple(k.degree() for k in proj) == (48,48)
assert sp.gcd(*proj).degree() == 0
good = [sp.Poly(k.clear_denoms()[1].primitive()[1].as_expr(), a, modulus=17)
        for k in proj]
assert tuple(k.degree() for k in good) == (48,48)
assert sp.gcd(*good).degree() == 0
print(17, (48,48), 0)

q = 73
grid = [k for k in range(q) if int(H.subs(a,k)) % q == 0]
assert grid == [24,36,47,65]
assert int(sp.Poly(H,a).LC())%q and all(int(sp.diff(H,a).subs(a,k))%q for k in grid)


def P(k):
    return sp.Poly(k,p,modulus=q)


def entry(f):
    return sp.Poly.from_dict({
        m:int(k.p)*pow(int(k.q),-1,q)%q
        for m,k in sp.Poly(f,p,domain=sp.QQ).terms()
    },p,modulus=q).as_expr()


degrees = []
for k in grid:
    dk = P(D.as_expr().subs(a,k))
    assert dk.degree() == 3
    m = M[[0,1,3],:].subs(a,k).applyfunc(entry)
    tests = constraints([entry(v) for v in minors(m)],k,P,entry)
    degrees.append(reduce(sp.gcd,[dk,*tests]).degree())
assert degrees == [0,0,0,0]
print(q, grid, degrees)
