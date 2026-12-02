#!/usr/bin/env python3
"""Two exact rational checks of the simultaneous Cauchy numerator ledger."""
from fractions import Fraction as F
from itertools import combinations
from math import prod
from sys import argv
assert argv[1:] in ([],["direct"])
direct=argv[1:]==["direct"]

def hull(S):
    if direct:
        n=len(S)
        return tuple((-1)**(n-k)*sum(prod(c) for c in combinations(S,n-k))
                     for k in range(n+1))
    f=(1,)
    for t in S:
        f=tuple((f[k-1] if k else 0)-t*(f[k] if k<len(f) else 0)
                for k in range(len(f)+1))
    return f

def eval_at(f,t):
    return sum(a*t**k for k,a in enumerate(f))

def den(S,t):
    if direct:
        value, derivative = F(1), F(0)
        for s in S:
            derivative, value = derivative*(t-s)+value, value*(t-s)
        assert value == 0
        return derivative
    return prod(t-s for s in S if s!=t)

options=[]
for m in range(11,15):
    for h in range(4):
        for e in range(2):
            maximum=m+e-18+2*h
            if maximum<0:
                continue
            options.append((m,h,e,maximum))
            f=tuple(F(i) for i in range(1,8-h))
            # Include one potential shared G/head value 0; f and K are disjoint.
            K=(F(0),)+tuple(F(i) for i in range(10,9+m))
            H=(f[0],) if e else ()
            Q=tuple(t for t in f if t not in H)
            u=lambda t: F(3) if h==3 else t+20
            R0=lambda t: F(2) if e else t+31
            R=lambda t: R0(t)*eval_at(hull(H),t)
            L=lambda t: t**maximum+1
            b=lambda t: -u(t)**2*L(t)
            d={t:b(t)/den(H+K,t) for t in H+K}
            dw={t:u(t)*eval_at(hull(Q),t)*L(t)/den(K,t) for t in K}
            dw2={t:-eval_at(hull(f),t)*eval_at(hull(Q),t)*L(t)/den(K,t) for t in K}
            diff={t:u(t)**3*R0(t)*L(t)/den(f+K,t) for t in f+K}
            for row,N in ((d,11),(dw,7),(dw2,3),(diff,14)):
                assert all(sum(t**j*c for t,c in row.items())==0 for j in range(N))
            for t in K:
                F0=eval_at(hull(f),t)
                assert F0*d[t]+u(t)*dw[t]==0
                assert F0*dw[t]+u(t)*dw2[t]==0
                assert F0*diff[t]+u(t)*R(t)*d[t]==0
                assert d[t]*dw2[t]==dw[t]**2
            if e:
                assert d[H[0]] and R(H[0])==0
assert options==[(11,3,1,0),(12,3,0,0),(12,3,1,1),
                 (13,2,1,0),(13,3,0,1),(13,3,1,2),
                 (14,2,0,0),(14,2,1,1),(14,3,0,2),(14,3,1,3)]
print("four simultaneous exact Cauchy rows on ten degree-compatible model supports")
formal=[(m,h,e,d) for m,h,e,d in options if h+e<=15-m]
assert formal==[(11,3,1,0),(12,3,0,0)]
print("distinct canceled/headless nonterminal formal slots leave only 11 and 12")
