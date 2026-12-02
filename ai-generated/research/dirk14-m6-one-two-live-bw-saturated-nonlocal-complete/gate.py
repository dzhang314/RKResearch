#!/usr/bin/env python3
"""Exact raw signed products and the headless real cancellation."""
from fractions import Fraction as Q
from math import prod
from sys import argv
assert argv[1:] in ([],["direct"])
direct=argv[1:]==["direct"]

def solve(a,b,c,d,y,z):
    if direct:
        assert a
        r=d-c*b/a
        assert r
        v=(z-c*y/a)/r
        return (y-b*v)/a,v
    det=a*d-b*c
    assert det
    return (y*d-b*z)/det,(a*z-y*c)/det

def signed(W,V,M):
    w=tuple(Q(z) for z in V)
    ds=[M*prod((W-y)/(t-y) for y in w if y!=t) for t in w]
    ell=[d*(t-W) for t,d in zip(w,ds)]
    assert all(ds) and all(ell)
    assert sum(ell)==sum(t*l for t,l in zip(w,ell))==0
    assert [sum(d*t**r for d,t in zip(ds,w)) for r in range(3)]==[M*W**r for r in range(3)]
    return w,ds,ell

for W,V,M,R,S,T in ((Q(3),(1,4,8),Q(5),Q(2),Q(7),Q(-4)),
                    (Q(-4),(-7,2,5),Q(-3),Q(6),Q(-1),Q(2)),
                    (Q(2),(-3,4,7),Q(4),Q(-2),Q(3),Q(9))):
    w,ds,ell=signed(W,V,M)
    b=[d*R/t for d,t in zip(ds,w)]
    beta=sum(b)-R*M/W
    c,v=solve(ell[1],ds[1],ell[2],ds[2],-b[1]*S,-b[2]*S)
    assert ell[1]*c+ds[1]*v==-b[1]*S and ell[2]*c+ds[2]*v==-b[2]*S
    assert beta==-R*M*prod(1-W/t for t in w)/W
    assert (1-W/w[0])*T*(R*S+W*v)==-beta*W*T*S/M

for W,V,M,b0,S,T in ((Q(3),(1,0,4),Q(5),Q(7),Q(-2),Q(4)),
                    (Q(-4),(-7,0,2),Q(-3),Q(6),Q(-1),Q(2))):
    w,ds,ell=signed(W,V,M)
    c,v=solve(ell[1],ds[1],ell[2],ds[2],-b0*S,Q(0))
    k=1-W/w[0]
    assert ds[1]-ds[2]*ell[1]/ell[2]==k*M
    assert k*T*W*v==-b0*W*T*S/M

for ei,eh,W,M,R,beta,S,T in ((Q(1),Q(2),Q(3),Q(7),Q(4),Q(9),Q(1),Q(-2)),
                             (Q(2),Q(-2),Q(-3),Q(11),Q(0),Q(4),Q(5),Q(6))):
    c,v=solve(ei,Q(0),eh,M,-beta*S,-(R*M/W)*S)
    k=-ei/eh
    assert k*T*(R*S+W*v)==-beta*W*T*S/M

for fprime,K,u,r,M,beta in ((Q(3),Q(-7),Q(2),Q(6),Q(5),Q(1)),
                            (Q(2),Q(5),Q(4),Q(-2),Q(3),Q(1))):
    b=beta-u*r*M/(fprime*K)
    d=M/K
    v=-b/d
    assert r-(fprime/u)*v==beta*fprime*K/(u*M)
print("seven exact signed-cut amplitude models and two headless ordinary cancellations")
