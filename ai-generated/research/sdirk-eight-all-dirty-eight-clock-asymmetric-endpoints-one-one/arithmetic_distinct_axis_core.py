#!/usr/bin/env python3
"""Actual distinct-axis singular pure arithmetic coefficients and reflection fold."""
from arithmetic_fast import (Rat,C,Z,ev,top,interp,q,kap,dp,det,deg,strip)
from itertools import combinations
from flint import fmpq_mpoly_ctx

h,r,s=map(Rat,C.gens())
u,v=1+1/r,1+1/s
a,b=-h,h;m=1+h
Lf=[3*m**4/35,Z,-6*m*m/7,Z,Rat(1)]
ell=lambda z:ev(Lf,z)
Fsites=(a,a+u,a+2*u);Rsites=(b,b-v,b-2*v)
fres=(Rat(1)/2,kap(u)/2,q(u)/2)
rres=(Rat(1)/2,kap(v)/2,q(v)/2)
T=interp(Fsites,fres);R=interp(Rsites,rres)
P=interp(Fsites,tuple(ell(z)/w for z,w in zip(Fsites,fres)))
Q=interp(Rsites,tuple(ell(z)/w for z,w in zip(Rsites,rres)))
piv=top(T,1)*top(R,2)-top(T,2)*top(R,1)
guards=(r,s,r-1,s-1,r-s,h,m,u,v,3*u-2,3*v-2,dp(u),dp(v),piv,
        *fres[1:],*rres[1:],top(T,2),top(R,2),ell(a),
        *(z-x for z,x in combinations(Fsites+Rsites,2)),
        v-u,v+u,v-2*u,v+2*u,2*v-u,2*v+u,kap(u)-kap(v),kap(u)+kap(v))
gu=tuple(g.n for g in guards)
assert all(gu)
def normalize(z):
    assert strip(z.d,gu).is_constant()
    return strip(z.n,gu)
A=normalize(det(P,T,R));B=normalize(det(Q,T,R))
swap=lambda W:C.from_dict({(i,k,j):v for (i,j,k),v in W.to_dict().items()})
I=swap(A);I/=I.leading_coefficient()
assert I==B
C0=fmpq_mpoly_ctx.get(('h','p','q'),ordering='lex')
def symmetric(P):
    assert swap(P)==P
    p,s=C0.gens()[1:];H=C0.gen(0)
    tbl={}
    n=max(abs(j-k) for i,j,k in P.to_dict())
    t=[C0.constant(2),p]
    for _ in range(2,n+1):t.append(p*t[-1]-s*t[-2])
    out=C0.constant(0)
    for (i,j,k),val in P.to_dict().items():
        if j<k:continue
        if j==k:out+=val * H**i*s**j
        else:out+=val*H**i*s**k*t[j-k]
    return out
def fold():
    S=swap(A);h,r,s=C.gens()
    D,rem=divmod(A-S,r-s);assert not rem
    E,F=symmetric(A+S),symmetric(D)
    assert (deg(E),deg(F))==((6,8,5),(6,7,5))
    return E,F
