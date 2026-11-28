#!/usr/bin/env python3
"""Certified archimedean/S-part bound for all scalar heads at fixed C'."""
from fractions import Fraction as Q
from math import prod
from itertools import product,combinations
from functools import cache
Z=tuple(map(Q,('0','1','1/9','1/6','1/4','1/2','2/3','5/6','3/2')))
P=tuple((x.denominator,x.numerator) for x in Z)
PR=(2,3,5,7,11)
M=[[abs(a*d-b*c) if (a,b)!=(c,d) else 1 for c,d in P] for a,b in P]
def vp(d,p):
 r=0
 while d%p==0:d//=p;r+=1
 return r
V=[[[p**vp(d,p) for d in row] for row in M] for p in PR]

def package(t):
    I=tuple(i for i in range(9) if i not in t)
    L=tuple(prod(V[v][j][i] for v,j in enumerate(t)) for i in I)
    return I,L
def pairs():
    return {package(t) for t in product(range(9),repeat=5)}

def irat(x,p):
    end=1
    while end**p<=x:end*=2
    start=end//2
    while end-start>1:
        m=(end+start)//2
        if m**p<=x:start=m
        else:end=m
    return start

@cache
def cmin(I,L):
    # Normalize n,d by max(|n|,d), and keep all but the smallest
    # of the profile |a*n-b*d| / paidCap. The order switches only
    # at rational endpoints or the following pairwise crossings.
    S={Q(-1),Q(1),*(Z[i] for i in I)}
    for ((a,b),u),((c,d),v) in combinations(zip((P[i] for i in I),L,strict=True),2):
        for sign in (-1,1):
            aa=a*v-sign*c*u
            bb=b*v-sign*d*u
            if aa:S.add(Q(bb,aa))
    T=tuple((P[i],u) for i,u in zip(I,L,strict=True))
    # n/d=∞ is a single endpoint after taking absolute values.
    x0=prod(sorted(Q(a,u) for (a,b),u in T)[1:])
    source=None
    for w in S:
        h=max(abs(w.numerator),w.denominator)
        zz=prod(sorted(Q(abs(a*w.numerator-b*w.denominator),u*h) for (a,b),u in T)[1:])
        assert zz>0
        if zz<x0:x0,source=zz,w
    return x0,source

def family(skip):
    A=set()
    for t in product(range(9),repeat=4):
        I=tuple(i for i in range(9) if i not in t)
        L=tuple(PR[skip]**vp(P[i][0],PR[skip])*
                prod(V[k][j][i] for k,j in zip((k for k in range(5) if k!=skip),t,strict=True))
                for i in I)
        A.add((I,L))
    return A

def cap(A,optim=None):
    r=(0,None,None)
    for I,L in A:
        if optim is None:
            u,x=cmin(I,L)
        else:u,x=optim(I,L)
        z=irat(Q(532)/u,len(I)-3)
        if z>r[0]:r=z,(I,L),(str(u),str(x))
    return r

def outside(T):
    # |x|>=T>=2; positive branch is monotone, negative branch
    # gives values no smaller than the at-infinity ratios.
    assert T>=2
    def F(I,L):
        return prod(sorted(Q(a*T-b,u*T) for (a,b),u in zip((P[i] for i in I),L,strict=True))[1:]),T
    return F


if __name__=='__main__':
    caps=[]
    for p in range(5):
        A=family(p)
        u=cap(A)
        caps.append(u[0])
        print('unavailable paid prime',PR[p],len(A),u,flush=True)
    assert caps==[45059,109920,20409,24020,63437]
    o=cap(pairs(),outside(16))
    assert o[0]==173028
    assert max(*caps,o[0],36*16)==173028
    print('outer |x|>=16',o)
    print('global max(|numerator|,denominator) <= 173028')
