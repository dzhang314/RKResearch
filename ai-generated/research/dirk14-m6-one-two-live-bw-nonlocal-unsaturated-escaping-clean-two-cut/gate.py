#!/usr/bin/env python3
"""Exact local disjoint-support pairing and signed clean checks."""
from fractions import Fraction as Q
from math import prod
from sys import argv
assert argv[1:] in ([], ["direct"])
direct=bool(argv[1:])
dot=lambda a,b:sum(x*y for x,y in zip(a,b))
W=Q(3)
for R in (Q(0),Q(-2),Q(5)):
    amps=list(map(Q,(1,2,4) if R else (1,0,4)))
    d=[Q(5)*prod((W-z)/(x-z) for z in amps if z!=x) for x in amps]
    b=[R*y/x for x,y in zip(amps,d)] if R else list(map(Q,(0,7,0)))
    ell=[y*(x-W) for x,y in zip(amps,d)]
    T,S=Q(11,3),Q(-7,4)
    U=-T/amps[0]
    E=[T+x*U for x in amps]
    delta=R*sum(d)/W
    beta=sum(b)-delta
    L=T+W*U
    assert beta and L and dot(ell,E)==0
    assert sum(d)==5 and dot(d,amps)==15 and dot(d,[x*x for x in amps])==45
    if direct:
        x,y=ell[1:]; a,c=d[1:]
        det=x*c-y*a
        assert det
        gamma=S*(b[2]*a-b[1]*c)/det
        V=S*(y*b[1]-x*b[2])/det
        N=[bi*S+li*gamma+di*V for bi,li,di in zip(b,ell,d)]
        assert E[0]==0 and N[1:]==[0,0] and dot(E,N)==0
        assert L*(R*S+W*V)==-beta*W*T*S/sum(d)
    else:
        assert dot(b,E)==beta*T+delta*L and dot(d,E)==sum(d)*L
        V=-S*dot(b,E)/dot(d,E)
        gamma=-(S*b[2]+V*d[2])/ell[2]
        assert all(bi*S+li*gamma+di*V==0 for bi,li,di in list(zip(b,ell,d))[1:])
        assert L*(R*S+W*V)==-beta*W*T*S/sum(d)
b=[Q(3),Q(0),Q(0)]; d=[Q(0),Q(2),Q(-5)]; X=[Q(0),W,W]
core=[Q(0),Q(5),Q(2)]
assert dot(d,core)==dot([y*x for y,x in zip(d,X)],core)==0
assert dot(d,X)==W*sum(d) and dot(d,[x*x for x in X])==W*dot(d,X)
assert b[0] and d[0]==X[0]==0
u,r,M,k,fprime,beta,S=map(Q,(2,3,5,7,11,13,17))
mu=M/k
mu_b=beta-u*r*M/(fprime*k)
if direct:
    V=-mu_b*S/mu
    assert r*S-(fprime/u)*V==beta*fprime*k*S/(u*M)
else:
    Lminus=beta*fprime*k*S/(u*M)
    V=(r*S-Lminus)*u/fprime
    assert mu_b*S+mu*V==0
print("Actual local two-cut product controls: live/zero multiplier, clean class, and headless cancellation verified.")
