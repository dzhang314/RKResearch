#!/usr/bin/env python3
"""Exact proper-pure/repeated-measurement next-tap algebra."""
from fractions import Fraction as Q
from math import prod
from sys import argv
assert argv[1:] in ([],['direct'])
direct=bool(argv[1:])
def ev(a,x):
    z=Q(0)
    for c in reversed(a): z=z*x+c
    return z
def interp(xs,ys):
    a=[[x**j for j in range(len(xs))]+[y] for x,y in zip(xs,ys)]
    for i in range(len(a)):
        k=next(k for k in range(i,len(a)) if a[k][i])
        a[i],a[k]=a[k],a[i];d=a[i][i];a[i]=[x/d for x in a[i]]
        for j in range(len(a)):
            if i!=j:
                q=a[j][i];a[j]=[x-q*y for x,y in zip(a[j],a[i])]
    return [r[-1] for r in a]
for e in (0,1):
    for seq,p in (((-4,2,6,1,3,9),Q(8,5)),((1,-3,7,4,6,2),Q(11)),((-5,-2,-1,2,3,7),Q(-3))):
        ts=list(map(Q,seq[:6-e]));old=ts[:-1];z=old[0];w=ts[-1]
        H=lambda x:prod(x-y for y in old)
        rho=lambda t:(t*t+1)/(t*t+3)
        Z=lambda t:t**e*(t-p)
        dh=lambda x:prod(x-y for y in old if y!=x)
        d=lambda x:prod(x-y for y in ts if y!=x)
        A,B,cw,D=Q(3,5),Q(-7,6),Q(2),Q(11)
        Delta=cw*rho(w)*Z(w)*d(w)
        E=D*z/(rho(z)*Z(z))
        polQ=[Q(3),Q(4)] if e else [Q(3),Q(4),Q(-2)]
        fv=[rho(t)*Z(t)*ev(polQ,t)/t for t in old]
        if direct:
            P=interp(old,fv);S=lambda x:ev(P,x)+H(x)*(x+3)
        else:
            S=lambda x:sum(y*prod((x-t)/(u-t) for t in old if u!=t) for u,y in zip(old,fv))+H(x)*(x+3)
        oldpart=sum(t*S(t)*(A+B*t)/(rho(t)*Z(t)*dh(t)) for t in old)
        original=oldpart+cw*(w*S(w)-rho(w)*Z(w)*ev(polQ,w))+D*ev(polQ,z)
        represented=sum(t*S(t)*((A+B*t)*(t-w)+Delta)/(rho(t)*Z(t)*d(t)) for t in ts)+E*S(z)
        assert original==represented
print("Both actual earlier-zero counts: six exact fresh-eighth representations with the repeat tap separate.")
for z,w,D,A,B,L in ((Q(2),Q(3),Q(0),Q(1),Q(4),Q(3)),(Q(-2),Q(5),Q(1),Q(0),Q(3),Q(5)),(Q(1),Q(-2),Q(-1),Q(3),Q(0),Q(2))):
    P=lambda x:(L*x*x+A*x-1)*(x+1)+B*z*x*x
    Q0=lambda x:(w-D*x)*(x+1)
    J=lambda x:w*L*x*x+(w*(L+A+B*z)-D)*x+w*A-D
    B0=lambda x:z*(w-D*x)*P(x+1)-Q0(x+1)*J(x)
    if direct:
        rem=interp(list(map(Q,range(2,7))),[B0(x) for x in range(2,7)])
        assert ev(rem,0)==B0(0) and ev(rem,-1)==B0(-1)
    for x in map(Q,range(2,7)):assert x*J(x)==w*P(x)+Q0(x)
    assert P(0)/Q0(0)==-1/w
for r,s in ((Q(-2),Q(0)),(Q(2),Q(1)),(Q(-1),Q(2)),(Q(3,5),Q(-8,3))):
    F=lambda x:r**x*(1-s*x)*(x+1)
    D3=lambda x:(F(x+3)-3*F(x+2)+3*F(x+1)-F(x))/r**x
    ps=interp([Q(2),Q(3),Q(4)],[D3(x) for x in (2,3,4)])
    assert ps[2]==-s*(r-1)**3
    if not s:assert ps[1]==(r-1)**3!=0
    if not direct:assert all(ev(ps,x)==D3(x) for x in (-1,1,5,8))
print("Next-event algebra: exact degree-four shifts and third differences, with zero diagonals included.")

