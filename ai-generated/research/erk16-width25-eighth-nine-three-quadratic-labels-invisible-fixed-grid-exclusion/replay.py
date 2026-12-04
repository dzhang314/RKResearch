#!/usr/bin/env python3
"""Exact six-row original fixed Lobatto primitive checks at prime 103."""
from itertools import permutations
from math import factorial
from flint import fmpq_poly, fq_default_ctx, fq_default_poly_ctx

p = 103
field = fq_default_ctx(p, 4, "w")
polys = fq_default_poly_ctx(field)
X = polys.gen()
zero, one = field(0), field(1)

def legendre8(x):
    q = (x*(x-1))**8
    for _ in range(8):
        q = q.derivative()
    return q/factorial(8)

exact = legendre8(fmpq_poly([0,1]))
L = legendre8(X)
assert all(int(v.denominator) % p != 0 for v in exact)
assert L == polys([field(int(v.numerator) % p) / field(int(v.denominator) % p)
                   for v in exact])
roots = [x for x,m in L.derivative().roots() if m == 1]
assert len(roots) == len(set(roots)) == 7 and zero not in roots and one not in roots
assert all(L(x) != zero for x in roots)
signed = [( (-1)**sum(q[i] > q[j] for i in range(5) for j in range(i+1,5)), q)
          for q in permutations(range(5))]

def polynomial_det(A):
    value = polys(0)
    for sign,q in signed:
        term = polys(sign)
        for i,j in enumerate(q):
            term *= A[i][j]
        value += term
    return value

def field_det(A):
    A = [r.copy() for r in A]
    det = one
    for j in range(len(A)):
        i = next((k for k in range(j,len(A)) if A[k][j] != zero),None)
        if i is None:
            return zero
        if i != j:
            A[i],A[j] = A[j],A[i]
            det = -det
        v = A[j][j]
        det *= v
        for k in range(j+1,len(A)):
            c = A[k][j]/v
            for m in range(j,len(A)):
                A[k][m] -= c*A[j][m]
    return det

def moment(q,x,j):
    return sum((q[k]*x**(j+k+1)/field(j+k+1) for k in range(q.degree()+1)),zero)

def rows(a,b,c,masked):
    rb = (b*L(b))/(a*L(a))
    rc = (c*L(c))/(a*L(a))
    def v(q,x):
        if masked:
            # Coefficient of eta multiplying the same unmasked moment.
            return [polys(moment(q*X,x,j))-X*moment(q,x,j) for j in range(5)]
        return [moment(q,x,j) for j in range(6)]
    r = [v(X,a),v(X**2,a),v(X*(X-a),b)]
    q = X*(X-a)*(X-b)
    x,y,z = [v(q,h) for h in (a,b,c)]
    r.extend([[yy-rb*xx for xx,yy in zip(x,y)],[zz-rc*xx for xx,zz in zip(x,z)]])
    q *= X-c
    x,y,z = [v(q,h) for h in (a,b,c)]
    r.append([(b-a)*(zz/rc-xx)-(c-a)*(yy/rb-xx) for xx,yy,zz in zip(x,y,z)])
    return r

n=0
for a,b,c in permutations(roots,3):
    r=rows(a,b,c,True)
    f=polynomial_det(r[:5])
    g=polynomial_det(r[:4]+[r[5]])
    assert f.degree()==g.degree()==5 and f.gcd(g).degree()==0,(a,b,c,f,g)
    assert field_det(rows(a,b,c,False))!=zero,(a,b,c)
    n+=1
assert n==210
print("Prime 103: seven simple interior fixed labels, nonzero endpoint and normalization factors.")
print("Single unknown clock mask: 210/210 pairs of degree-five minors coprime.")
print("Exact degree-five ghost model: 210/210 nonsingular six-by-six stopped matrices.")
