#!/usr/bin/env python3
"""Independent exact diagnostics for the eight-site three-moment numerator."""
from fractions import Fraction as F
from itertools import combinations
from math import prod
from sys import argv

assert argv[1:] in ([],["direct"])
direct=argv[1:]==["direct"]

def at(f,t):
    y=0
    for a in reversed(f): y=t*y+a
    return y

def hull(S):
    if direct:
        n=len(S)
        return tuple((-1)**(n-k)*sum(prod(z) for z in combinations(S,n-k))
                     for k in range(n+1))
    a=(1,)
    for s in S:
        a=tuple((a[k-1] if k else 0)-s*(a[k] if k<len(a) else 0)
                for k in range(len(a)+1))
    return a

def interpolate(S,V):
    if not direct:
        return tuple(sum(V[t]*F(hull(tuple(s for s in S if s!=t))[k],
                                 prod(t-s for s in S if s!=t)) for t in S)
                     for k in range(len(S)))
    n=len(S)
    M=[[F(t**j) for j in range(n)]+[V[t]] for t in S]
    for j in range(n):
        k=next(i for i in range(j,n) if M[i][j])
        M[k],M[j]=M[j],M[k]
        u=M[j][j]
        M[j]=[v/u for v in M[j]]
        for i in range(n):
            if i!=j:
                u=M[i][j]
                M[i]=[v-u*w for v,w in zip(M[i],M[j])]
    return tuple(r[-1] for r in M)

for S in (tuple(F(s,15) for s in (-5,0,2,3,7,9,15,19)),
          tuple(F(s,7) for s in (-7,-4,-2,3,4,11,12,15))):
    delta={t:prod(t-s for s in S if s!=t) for t in S}
    K=hull(S)
    for e in range(8):
        a={t:t**e/delta[t] for t in S}
        moments=tuple(sum(t**j*a[t] for t in S) for j in range(3))
        assert (not any(moments))==(e<=4)
        assert interpolate(S,{t:a[t]*delta[t] for t in S}) == tuple(F(k==e) for k in range(8))
        assert all(at(K,t)==0 for t in S)
    W=(F(3),F(-1),F(4),F(2),F(-3))
    a={t:at(W,t)/delta[t] for t in S}
    raw=[(t,a[t],F(1)) for t in S]
    t=S[2]
    raw=[r for r in raw if r[0]!=t]+[(t,3*a[t],F(1,2)),(t,a[t],F(1,2))]
    raw.extend(((F(2),F(4),F(0)),(F(2),F(-1),F(0))))
    assert all(sum(d*w*w for c,d,w in raw if c==t)==v for t,v in a.items())
    assert not sum(d*w*w for c,d,w in raw if c==F(2))
    assert all(not sum(c**j*d*w*w for c,d,w in raw) for j in range(3))
    assert interpolate(S,{t:a[t]*delta[t] for t in S})==W+(0,0,0)
print("two exact eight-site supports: three moments cut precisely to numerator degree four")
print("actual pooled square agrees with literal split and unheaded signed models")
for h in range(4):
    assert (3-h)+4==7-h<8 and ((7-h<=4)==(h==3))
print("all four degree ledgers force the final common divisor to degree three")
