#!/usr/bin/env python3
"""Exact independent pure-sixth Cauchy and h2-leading-coefficient arithmetic."""
from fractions import Fraction as Q
from math import prod
from sys import argv
assert argv[1:] in ([],['direct'])
direct=bool(argv[1:])
def ev(a,x):
    z=Q(0)
    for p in reversed(a): z=z*x+p
    return z
def interp(ts,ys):
    a=[[t**k for k in range(len(ts))]+[v] for t,v in zip(ts,ys)]
    for i in range(len(a)):
        j=next(j for j in range(i,len(a)) if a[j][i])
        a[i],a[j]=a[j],a[i];p=a[i][i];a[i]=[c/p for c in a[i]]
        for j in range(len(a)):
            if i!=j:
                s=a[j][i];a[j]=[x-s*y for x,y in zip(a[j],a[i])]
    return [row[-1] for row in a]
for e in (0,1):
    for seq,pole in (((1,3,-2,5,8),Q(3,2)),((-1,-3,-5,3,7),Q(2)),((2,-1,3,4,-7),Q(1,2))):
        ts=list(map(Q,seq[:5-e]));h=lambda x:prod(x-t for t in ts)
        dh=lambda x:prod(x-t for t in ts if t!=x)
        rho=lambda t:(t*t+1)/(t*t+3)
        Q0=[Q(3),Q(4),Q(-2)]
        row=lambda b:sum(t*b(t)/(rho(t)*t**e*(t-pole)*dh(t)) for t in ts)
        # Lagrange Q(pi); the weighted matching data include their t^e factor.
        if direct:
            pol=interp(ts,[ev(Q0,t) for t in ts])
            result=ev(pol,pole)/h(pole)
        else: result=ev(Q0,pole)/h(pole)
        assert result==-row(lambda t:rho(t)*t**(e-1)*ev(Q0,t))
        for j in range(1,8):
            m=lambda k:row(lambda t:t**(k-1))
            assert m(j)-pole*m(j-1)==sum(t**j/(rho(t)*t**e*dh(t))/t for t in ts)
print("Actual proper sixth: exact evaluation at its pure clock and the old weighted Cauchy hull in both e cases.")
def mul(a,b):
    z=[Q(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):z[i+j]+=x*y
    return z
def divrem(a,b):
    x=list(a);q=[Q(0)]*(len(a)-len(b)+1)
    for j in range(len(q)-1,-1,-1):
        q[j]=x[j+len(b)-1]/b[-1]
        for k,v in enumerate(b): x[j+k]-=q[j]*v
    return q,x[:len(b)-1]
for r,c2,c1,c0 in ((Q(2),Q(-1),Q(3),Q(7)),(Q(-2),Q(0),Q(3,4),Q(3)),(Q(1,2),Q(3),Q(2),Q(7,3)),(Q(0),Q(-9),Q(-5),Q(4))):
    H=[c0,c1,c2,Q(0),-r,Q(1)]
    a=H[:];a[0]-=ev(H,r)
    if direct: v,zero=divrem(a,[-r,Q(1)])
    else: v=[c2*r+c1,c2,Q(0),Q(0),Q(1)];zero=[Q(0)]
    assert not any(zero) and mul(v,[-r,Q(1)])==a
    # p=xS=x²v, then perform exact anchored integration and divide by x².
    I_over=[Q(0)]+[u/Q(i+3) for i,u in enumerate(v)]
    P=mul([-r,Q(1)],I_over)
    if direct:
        _,rem=divrem(P,H)
    else:
        # x^6-rx^5 = xH - h2*x^3-h1*x²-h0*x.
        xH=[Q(0)]+H
        rem=[x-y/7 for x,y in zip(P,xH)]
        assert not any(rem[4:])
    assert rem[3]==Q(3,28)*c2
print("Surviving-looking quadratic seed: exact degree-three remainder coefficient 3 h2 / 28 in four rational controls.")
for a,k,b,d in ((Q(2),Q(3),Q(1),Q(-2)),(Q(4),Q(-1),Q(0),Q(3)),(Q(7),Q(0),Q(3),Q(5))):
    P=lambda U:(U-a)*(U-k)-b*d
    if direct: assert interp(list(map(Q,(1,2,3))),[P(x) for x in (1,2,3)])[-1]==1
    else: assert P(2)-2*P(1)+P(0)==2
print("Charged inverse zero: exact monic quadratic moment bracket, including kappa zero.")

