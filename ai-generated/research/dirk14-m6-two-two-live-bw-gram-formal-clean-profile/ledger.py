#!/usr/bin/env python3
"""Independent checks of the fixed rational Gram and polynomial degree ledger."""
from fractions import Fraction as Q
from itertools import combinations
from math import comb, isqrt, prod
from sys import argv

assert len(argv) == 2 and argv[1] in ("fast", "direct")
direct = argv[1] == "direct"
D = (1, -27, 225, -825, 1485, -1287, 429)
L = lambda n: tuple((-1) ** (n-i) * comb(n, i) * comb(n+i, i) for i in range(n+1))
assert tuple(Q(i*L(7)[i], 56) for i in range(1, 8)) == D
integral = lambda a: sum(Q(x, i+1) for i, x in enumerate(a))
bs = sum(Q(x, i+2) for i, x in enumerate(D))
b0 = integral(D) - bs
assert bs == b0 == Q(1, 56)
if direct:
    # Solve the 7x7 Hilbert Gram against endpoint evaluation.
    A = [[Q(1, i+j+1) for j in range(7)] + [Q(1)] for i in range(7)]
    for j in range(7):
        p = A[j][j]
        assert p > 0
        A[j] = [x/p for x in A[j]]
        for i in range(7):
            if i == j:
                continue
            t = A[i][j]
            A[i] = [u-t*v for u,v in zip(A[i],A[j])]
    k = sum(row[-1] for row in A)
else:
    sqnorm = lambda a: sum(Q(x*y, i+j+1) for i,x in enumerate(a) for j,y in enumerate(a))
    norms = tuple(sqnorm(L(i)) for i in range(7))
    assert norms == tuple(Q(1,2*i+1) for i in range(7))
    assert all(sum(L(i)) == 1 for i in range(7))
    k = sum(1/norm for norm in norms)
assert k == 49 and bs - bs*bs*k == Q(1,448)
print("Fixed Gram and genuine terminal", k, b0, bs, bs-bs*bs*k)
assert 17-2-8 == (5-2)+(6-2) == 7
for t in range(3):
    m = 13-t
    assert m + (2+t) + 2 == 17
    for deg_g in range(3-t):
        deg_f = 6-t
        cap = max(deg_g+9,deg_f+5)
        inter = min(9-deg_f,5-deg_g)+1
        rank = 10+6-inter
        assert cap+1 == rank == m-1
    print("Formal proper clocks, head count, sharp one-pole-less span", t, m, m-1)

def ev(f, z, p):
    return sum(a*pow(z,i,p) for i,a in enumerate(f)) % p

def hull(roots, p):
    n = len(roots)
    if direct:
        return [(-1)**(n-i)*sum(prod(r) for r in combinations(roots,n-i)) % p
                for i in range(n+1)]
    f = [1]
    for r in roots:
        g = [0]*(len(f)+1)
        for i,a in enumerate(f):
            g[i] = (g[i]-r*a)%p
            g[i+1] = (g[i+1]+a)%p
        f = g
    return f

for p in (1237,1361,202751,202987):
    assert 429%p and p>17 and all(p%i for i in range(2,isqrt(p)+1))
    roots = tuple(r for r in range(p) if ev(D,r,p)==0)
    assert len(roots)==6 and 0 not in roots and 1 not in roots
    assert [429*a%p for a in hull(roots,p)] == [a%p for a in D]
    terms=[]
    for rho in roots:
        pol=hull((0,)+tuple(r for r in roots if r!=rho),p)
        for a in roots:
            if a == rho:
                continue
            if direct:
                value=sum(Q(c*a**(i+1),i+1) for i,c in enumerate(pol))
                n=value.numerator*pow(value.denominator,-1,p)%p
            else:
                n=sum(c*pow(a,i+1,p)*pow(i+1,-1,p) for i,c in enumerate(pol))%p
            assert n and ev(pol,rho,p)
            terms.append(n)
    assert len(terms)==30
    print(p, "proper fixed cross-cardinal guards", len(terms), prod(terms)%p)
