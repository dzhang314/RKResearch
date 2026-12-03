#!/usr/bin/env python3
"""Independent exact checks for the proper high-pure seventh equation."""
from fractions import Fraction as Q
from math import prod
from sys import argv
assert argv[1:] in ([],['direct'])
direct=bool(argv[1:])
def ev(a,x):
    z=Q(0)
    for u in reversed(a): z=z*x+u
    return z
def interp(ts,ys):
    a=[[t**j for j in range(len(ts))]+[v] for t,v in zip(ts,ys)]
    for i in range(len(a)):
        j=next(j for j in range(i,len(a)) if a[j][i])
        a[i],a[j]=a[j],a[i];p=a[i][i];a[i]=[c/p for c in a[i]]
        for j in range(len(a)):
            if i!=j:
                s=a[j][i];a[j]=[x-s*y for x,y in zip(a[j],a[i])]
    return [row[-1] for row in a]
for e in (0,1):
    for seq,r in (((1,2,-3,5,8,13),Q(3,2)),((-1,-3,-5,3,7,8),Q(2)),((2,-1,3,4,-7,5),Q(1,2))):
        ts=list(map(Q,seq[:6-e]));h=lambda x:prod(x-t for t in ts)
        dh=lambda x:prod(x-t for t in ts if t!=x)
        rho=lambda t:(t*t+1)/(t*t+3)
        V=[Q(2),Q(3),Q(5)]
        high=interp(ts,[ev(V,t) for t in ts]) if direct else V
        L=sum(ev(V,t)/((t-r)*dh(t)) for t in ts)
        assert -h(r)*L==ev(high,r)
        for k in range(8):
            M=sum(t**k/(rho(t)*t**e*dh(t)) for t in ts)
            N=lambda j:sum(t**j/(rho(t)*t**e*(t-r)*dh(t)) for t in ts)
            assert M==N(k+1)-r*N(k)
print("Both actual earlier-zero histories: six exact pure Cauchy reads and paid weighted hull relations.")
for r,v,D,l,A,B in ((Q(2),Q(3),Q(0),Q(3),Q(3,5),Q(1)),(Q(-3),Q(7),Q(5),Q(3),Q(-1),Q(5)),(Q(3),Q(2),Q(1),Q(2),Q(4),Q(0))):
    p=lambda x:(A*x-1)*(x-l)+B*v*x*x
    q=lambda x:(r-D*x)*(x-l)
    Z=lambda x:l*(D-r*A)+(r*(A+B*v)-D)*x
    outer=lambda x:v*(r-D*x)*p(x+1)-q(x+1)*Z(x)
    if direct:
        got=interp(list(map(Q,(2,3,5,6))),[outer(x) for x in (2,3,5,6)])
        assert ev(got,0)==outer(0) and ev(got,-1)==outer(-1)
    for x in range(2,7):
        assert r*p(x)+q(x)==x*Z(x)
        assert x*outer(x)==v*x*(r-D*x)*p(x+1)-q(x+1)*(r*p(x)+q(x))
    assert p(0)/q(0)==-1/r
print("Actual pure-seventh cubic shift: exact cross-products with and without a nonzero current diagonal.")
for r in (Q(-2),Q(-1),Q(2),Q(5,7),Q(8)):
    def row(X,xi):
        m={3:Q(1),4:Q(4),5:Q(10),6:Q(20)}
        n={4:r**3*xi+1,5:r**4*xi+r+4}
        B=-r*r*xi/6;A=(1+r*r*(Q(8,3)-r)*xi)/4
        err=r*(1-Q(X,2))*n[X-1]-(A*X-1)*m[X-1]-B*X*m[X]
        return err*(-2 if X==5 else -1)
    want=[[r*r*(3*r*r-10*r+10),3*r+2],
          [r*r*(2*r**3-15*r+20),2*r*r+8*r+5]]
    if direct: assert [[row(X,1)-row(X,0),row(X,0)] for X in (5,6)]==want
    else: assert all(row(X,2)==2*a+b for X,(a,b) in zip((5,6),want))
    assert want[0][0]*want[1][1]-want[1][0]*want[0][1]==10*r*r
print("The true BX M_X debit: five independent nonvanishing 10r² determinants.")

