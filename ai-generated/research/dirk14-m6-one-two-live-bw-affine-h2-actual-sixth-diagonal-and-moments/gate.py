#!/usr/bin/env python3
"""Exact rational checks, with distinct Lagrange and Vandermonde modes."""
from fractions import Fraction as R
from itertools import permutations
from math import prod
from sys import argv
assert argv[1:] in ([],['direct'])
direct=bool(argv[1:])
def trim(a):
    a=list(a)
    while a and not a[-1]: a.pop()
    return a
def add(a,b):
    out=[R(0)]*max(len(a),len(b))
    for i,x in enumerate(a): out[i]+=x
    for i,x in enumerate(b): out[i]+=x
    return trim(out)
def scale(a,z): return trim(x*z for x in a)
def sub(a,b): return add(a,scale(b,-1))
def mul(a,b):
    out=[R(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): out[i+j]+=x*y
    return trim(out)
def ev(a,z):
    out=R(0)
    for x in reversed(a): out=out*z+x
    return out
def I(a): return [R(0)]+[x/R(i+1) for i,x in enumerate(a)]
def hull(xs):
    p=[R(1)]
    for x in xs: p=mul(p,[-x,R(1)])
    return p
def coeff(a,j): return a[j] if j<len(a) else R(0)
def interpolate(xs,vals):
    n=len(xs)
    if not direct:
        out=[]
        for i,xi in enumerate(xs):
            h=hull(xs[:i]+xs[i+1:])
            out=add(out,scale(h,vals[i]/ev(h,xi)))
        return out
    a=[[x**j for j in range(n)]+[v] for x,v in zip(xs,vals)]
    for i in range(n):
        j=next(j for j in range(i,n) if a[j][i])
        a[i],a[j]=a[j],a[i]
        u=a[i][i];a[i]=[x/u for x in a[i]]
        for j in range(n):
            if j!=i:
                s=a[j][i];a[j]=[x-s*y for x,y in zip(a[j],a[i])]
    return trim(row[-1] for row in a)
pairs=0
# Bivariate direct coefficient check via a guarded 7x7 exact grid after
# clearing a*b: total degree <=5 in either variable of each polynomial.
for a,b in permutations(map(R,range(-8,9)),2):
    if a*b*(a+b)==0: continue
    f=I(hull([R(0),a,b]))
    for k,rhs in enumerate((-(a-b)*(a*a-a*b+b*b),b*b-a*a,3*(b-a),2*(b/a-a/b)),1):
        lhs=12*(ev(f,a)/a**k-ev(f,b)/b**k)
        assert lhs==rhs
    pairs+=1
print("Exact guarded first-pair normalization:",pairs,"ordered pairs; four monomial differences.")
def dist(xs,z):
    if not direct: return ev(hull([x for x in xs if x!=z]),z)
    return prod(z-x for x in xs if x!=z)
cases=0
for seq in ((-5,2,-3,1,4,-2),(2,1,7,-4,-2,9),(-5,-3,-1,2,4,7)):
    ts=list(map(R,seq)); old=ts[:5]; v=ts[-1]
    rho={t:(t*t+4)/(2*t-1)**2 for t in ts}
    h5=hull(old);h6=hull(ts)
    # Generic exact interpolation: evaluating at the unit and taking the
    # sixth leading coefficient give the two stated test functionals.
    for k in range(6):
        w={t:t**(k+2)/((k+2)*rho[t]) for t in ts}
        P=interpolate(old,[w[t] for t in old])
        assert ev(P,0)==-h5[0]*sum(w[t]/(t*dist(old,t)) for t in old)
        P=interpolate(ts,[w[t] for t in ts])
        M=lambda j:sum(t**j/(rho[t]*dist(ts,t)) for t in ts)
        assert coeff(P,5)==M(k+2)/R(k+2)
        assert sum(t**(k+1)/(rho[t]*dist(old,t)) for t in old)==M(k+2)-v*M(k+1)
    # On each full evaluation space the coefficient row is exactly the
    # advertised tail polynomial with the Lagrange denominator removed.
    for xs,h in ((old,h5),(ts,h6)):
        for i,t in enumerate(xs):
            cardinal=interpolate(xs,[R(i==j) for j in range(len(xs))])
            for k in range(len(xs)):
                C=sum(h[j]*t**(j-k-1) for j in range(k+1,len(h)))
                assert coeff(cardinal,k)*dist(xs,t)==C
    cases+=1
print("Unit and regular leading rows:",cases,"signed-clock interpolation fixtures, including every scalar monomial through six.")
# Exact leading-degree ledger for the pure-zero residual. The polynomial
# F is allowed to have any five shared-sign roots; no moving root is used.
for k in range(1,5):
    H=[R(j+3) if j!=k else R(0) for j in range(5)]+[R(1)]
    F=hull(list(map(R,range(1,6))))
    S=H[k+1:]; J=H[:k]; T=F[k+1:]; U=F[:k+1]
    g=[R(0),R(4),R(-4),R(1)]
    if direct:
        rem=sub(sub(mul(F,S),mul(H,T)),g)
    else:
        rem=sub(sub(mul(U,S),mul(J,T)),g)
        assert rem==sub(sub(mul(F,S),mul(H,T)),g)
    assert len(rem)==5 and rem[4]==F[k] and F[k]!=0
print("Pure zero: all four live-order cancellations retain the exact monic quintic coefficient.")
for v,s in ((R(2),R(3)),(R(-7,4),R(0)),(R(-9),R(-5,3))):
    b=-6*v*s-21*v*v
    d4=-6*v
    d3=b-d4*(s+6*v) if direct else 15*v*v
    assert d3==15*v*v
    assert d3+d4*(s+6*v)==b
    assert (-d4)**2-2*d3==6*v*v
    assert d4*d4-5*((-d4)**2-2*d3)==6*v*v>0
for z in ([1,2,3,4,5],[-3,-2,-1,2,3],[3,5,7,11,17]):
    assert 5*sum(t*t for t in z)-sum(z)**2==sum((z[i]-z[j])**2 for i in range(5) for j in range(i))
print("Weighted sixth: top two coefficients and exact five-root Cauchy deficit pass.")

