#!/usr/bin/env python3
"""Exact early proper-pure factorizations, including a concurrent zero."""
from fractions import Fraction as Q
from math import prod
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
        a[i],a[j]=a[j],a[i];p=a[i][i];a[i]=[c/p for c in a[i]]
        for j in range(n):
            if i!=j:
                s=a[j][i];a[j]=[x-s*y for x,y in zip(a[j],a[i])]
    return [row[-1] for row in a]
for e in (0,1):
    for seq,pole in (((-4,2,6,1,3,9),Q(8,5)),((1,-3,7,4,6,2),Q(11)),((-5,-2,-1,2,3,7),Q(-3))):
        ts=list(map(Q,seq[:6-e]));old=ts[:-2];v,w=ts[-2:]
        Z=lambda t:t**e*(t-pole)
        assert not Z(pole) and ((Z(0)==0)==bool(e)) and all(Z(t) for t in ts)
        H=lambda x:prod(x-y for y in old)
        rho=lambda t:(t*t+1)/(t*t+3)
        d=lambda t:prod(t-y for y in ts if y!=t)
        k,cv,cw=Q(2),Q(3,5),Q(-8,3)
        A,B=cv*rho(v)*Z(v)*H(v),cw*rho(w)*Z(w)*H(w)
        polys=([Q(1)],[Q(9),Q(-3),Q(2,5)]) if not e else ([Q(1)],[Q(9),Q(-3)])
        for q in polys:
            fv=[rho(t)*Z(t)*ev(q,t)/t for t in old]
            if direct:
                pol=interp(old,fv)
                S=lambda x:ev(pol,x)+H(x)*(x+3)
            else:
                S=lambda x:sum(y*prod((x-t)/(u-t) for t in old if u!=t) for u,y in zip(old,fv))+H(x)*(x+3)
            # Both pure rows have zero literal input. The earlier proper pure
            # ordinary coefficient is zero; at the zero event it need not be.
            assert Q(0)*pole*S(pole)-Z(pole)*ev(q,pole)==0
            if e: assert Q(5,3)*0*S(Q(0))-Z(0)*ev(q,Q(0))==0
            base=sum(t*S(t)/(rho(t)*Z(t)*prod(t-y for y in old if y!=t)) for t in old)
            left=k*base+cv*(v*S(v)-rho(v)*Z(v)*ev(q,v))+cw*(w*S(w)-rho(w)*Z(w)*ev(q,w))
            right=sum(t*S(t)/(rho(t)*Z(t)*d(t))*(k*(t-v)*(t-w)+A*(t-w)+B*(t-v)) for t in ts)
            assert left==right
            assert B==cw*rho(w)*Z(w)*d(w)/(w-v)
        M=lambda j:sum(t**j/(rho(t)*Z(t)*prod(t-y for y in ts[:-1] if y!=t)) for t in ts[:-1])
        N=lambda j:sum(t**j/(rho(t)*Z(t)*d(t)) for t in ts)
        for j in range(8):
            assert M(j)==N(j+1)-w*N(j)
print("Six exact proper-pole fixtures: both distinct pure-factor histories and genuine two-tap divided weights.")
for pole,coef in ((Q(2,3),Q(7)),(Q(-5),Q(2)),(Q(3),Q(-4))):
    t=list(map(Q,[-4,1,2,7,9]))
    rho=lambda x:x/(coef*(x-pole))
    f=[x/rho(x) for x in t]
    A=interp(t,f) if direct else [coef*(-pole),coef,0,0,0]
    assert all(ev(A,x)==v for x,v in zip(t,f))
    assert ev(A,pole)==0 and A[1]!=0
print("Five-live alternative yields the true affine seed vanishing at the actual pure proper clock.")

