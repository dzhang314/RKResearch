#!/usr/bin/env python3
"""Exact signed hull, adjacent coefficient and real-derivative fixtures."""
from fractions import Fraction as Q
from math import prod, factorial
from sys import argv
assert argv[1:] in ([],['direct'])
direct=bool(argv[1:])
def ev(a,x):
    z=Q(0)
    for c in reversed(a): z=z*x+c
    return z
def interp(ts,ys):
    n=len(ts);a=[[t**k for k in range(n)]+[v] for t,v in zip(ts,ys)]
    for i in range(n):
        j=next(j for j in range(i,n) if a[j][i])
        a[i],a[j]=a[j],a[i];p=a[i][i];a[i]=[x/p for x in a[i]]
        for j in range(n):
            if i!=j:
                s=a[j][i];a[j]=[x-s*y for x,y in zip(a[j],a[i])]
    return [row[-1] for row in a]
for e in (0,1):
    for seq,p in (((-6,-3,-2,1,4,7),Q(2,3)),((1,2,-5,6,9,11),Q(5)),((-5,2,3,8,10,12),Q(-4))):
        ts=list(map(Q,seq[:6-e]));old=ts[:-1];w=ts[-1]
        Z=lambda t:t**e*(t-p)
        rho=lambda t:(t*t+1)/(t*t+3)
        wt=lambda t,xs:1/(rho(t)*Z(t)*prod(t-u for u in xs if u!=t))
        M=lambda j:sum(wt(t,old)*t**j for t in old)
        N=lambda j:sum(wt(t,ts)*t**j for t in ts)
        assert all(M(j)==N(j+1)-w*N(j) for j in range(8))
        L=lambda x:3*x*x-7*x+Q(1,6)
        vs=[L(t) for t in ts]
        ell=interp(ts,vs)[-1] if direct else sum(v/prod(t-u for u in ts if u!=t) for t,v in zip(ts,vs))
        assert ell==0
print("Six signed pure/fresh fixtures, both actual zero histories, and the exact old-to-new weighted hull relation.")
for u,w,l,A,B in ((Q(3),Q(5),Q(7,3),Q(-1,4),Q(2,5)),(Q(-2),Q(1),Q(3),Q(5),Q(6)),(Q(3),Q(3),Q(-2),Q(2),Q(3,7))):
    P=lambda x:(A*x-1)*(x-l)+B*u*x*x
    Q0=lambda x:w*(x-l)
    F=lambda x:u*x*w*P(x+1)-Q0(x+1)*(w*P(x)+Q0(x))
    if direct:
        a=interp(list(map(Q,(2,3,5,6))),[F(x) for x in (2,3,5,6)])
        assert all(ev(a,x)==F(x) for x in (Q(-1),Q(0),Q(4),Q(7)))
    else:
        dd=[F(x) for x in range(7)]
        for _ in range(4):dd=[y-x for x,y in zip(dd,dd[1:])]
        assert dd==[0,0,0]
    assert P(0)/Q0(0)==-1/w
print("Three exact padded cubic adjacent-shift checks, with lambda at a sampled index and w=u retained.")
for w in map(Q,(-2,1,3)):
    for order in range(1,6):
        if direct:
            m=[(Q(factorial(j),factorial(j-order))*w**(j-order) if j>=order else Q(0)) for j in range(8)]
        else:
            m=[Q(0)]*8;m[order]=Q(factorial(order))
            for j in range(order+1,8):m[j]=w*j*m[j-1]/(j-order)
        assert all((j-order)*m[j]==w*j*m[j-1] for j in range(2,8))
        assert all(not x for x in m[:order]) and m[order]
print("Fifteen exact anchored derivative recurrences, supporting the consecutive-real-derivative obstruction.")

