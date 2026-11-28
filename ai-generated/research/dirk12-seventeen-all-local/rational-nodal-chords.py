#!/usr/bin/env python3
"""Exact rational quartic secants/tangents generating six-body split triples."""
from fractions import Fraction as Q
from math import isqrt,prod
from itertools import combinations

F=tuple(33*k for k in (17,-368,2376,-4191,2211))
C=(Q(1,3),Q(1,2),Q(2,3))
seed=(Q(2,33),Q(2,11),Q(5,6))
def val(p,t):
    r=Q(0)
    for a in p[::-1]:r=r*t+a
    return r
def slope(d):return tuple((i+1)*s for i,s in enumerate(d[1:]))
def split(t,y):
    s=(33*t**3-36*t+4)/(33*t*t-40*t+4)
    d=4*y/(33*(33*t*t-40*t+4))
    a,b=(s-t+d)/2,(s-t-d)/2
    P=4*(10*s-9)/33;Q0=4*(s-1)/33
    assert (t+a+b,t*a+t*b+a*b,t*a*b)==(s,P,Q0)
    return tuple(sorted((t,a,b)))
def sqrtq(e):
    if e<0:return None
    p,q=isqrt(e.numerator),isqrt(e.denominator)
    if p*p==e.numerator and q*q==e.denominator:return Q(p,q)
    return None
def div(p,t):
    q=[p[-1]]
    for a in p[-2:0:-1]:q.append(a+t*q[-1])
    assert p[0]+t*q[-1]==0
    return tuple(q[::-1])
def added(P,Q0=None):
    a,y=P
    if not y:return None
    v=val(slope(F),a)/(2*y)
    if Q0 is None:
        b=a
        w=val(slope(slope(F)),a)/(4*y)-v*v/(2*y)
    else:
        b,z=Q0
        if b==a:return None
        w=(z-y-v*(b-a))/(b-a)**2
    f=(y-v*a+w*a*a,v-2*w*a,w)
    sq=[Q(0)]*5
    for i,x in enumerate(f):
        for j,v in enumerate(f):sq[i+j]+=x*v
    h=tuple(a-b for a,b in zip(F,sq,strict=True))
    h=div(div(div(h,a),a),b)
    if not h[-1]:return None
    t=-h[0]/h[-1];z=val(f,t)
    assert z*z==val(F,t)
    return t,z

def points(rounds=3,maxbits=144):
    L={(x,s*sqrtq(val(F,x))) for x in seed for s in (-1,1)}
    U=set(L);recent=L
    for _ in range(rounds):
        V=set()
        for P in sorted(recent):
            for Q0 in (None,*sorted(U)):
                for a,b in ((P,Q0),) if Q0 is None else ((P,Q0),(Q0,P)):
                    r=added(a,b)
                    if not r:continue
                    x,y=r
                    if max(abs(x.numerator).bit_length(),x.denominator.bit_length())>maxbits:continue
                    V.add((x,y));V.add((x,-y))
        recent=V-U;U|=V
        if not recent:break
        # Further enough to see simple p-adic reductions; avoid giant
        # lists as this is a constructive family, not an exhaustive claim.
        if len(U)>115:break
    return sorted(U)
if __name__=='__main__':
    P=points()
    L=sorted({split(*x) for x in P if len({0,1,*C,*split(*x)})==8},
             key=lambda q:sum(abs(x.numerator).bit_length()+x.denominator.bit_length() for x in q))
    print('exact curve points and split triples',len(P),len(L),flush=True)
    for T in L[:8]:
        print('exact split:',T,flush=True)
    for p in (13,17,23):
        S=[]
        for T in L:
            U={Q(0),Q(1),*C,*T}
            if any(x.denominator%p==0 for x in U):continue
            Z={x.numerator*pow(x.denominator,-1,p)%p for x in U}
            if len(Z)==8:S.append(T)
        print('clean local split',p,len(S),S[:2],flush=True)
