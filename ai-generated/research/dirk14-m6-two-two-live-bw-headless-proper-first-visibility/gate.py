#!/usr/bin/env python3
"""Exact controls for prefix-supported cores and the low-grade head multiplier."""
from fractions import Fraction as F
from itertools import combinations, permutations
import sys
assert sys.argv[1:] in ([],["fast"],["direct"])
direct=sys.argv[1:]==["direct"]

def solve(M,b):
    n=len(b)
    a=[list(map(F,row))+[F(y)] for row,y in zip(M,b)]
    for j in range(n):
        k=next(k for k in range(j,n) if a[k][j])
        a[j],a[k]=a[k],a[j]
        a[j]=[x/a[j][j] for x in a[j]]
        for k in range(n):
            if k!=j:
                t=a[k][j]
                a[k]=[u-t*v for u,v in zip(a[k],a[j])]
    return [x[-1] for x in a]

l=list(map(F,[-9,-3,-1,0,2,5,8]))
n=0
for a in l:
    other=[r for r in l if r!=a]
    for k in (0,1,2):
        for S in combinations(other,k):
            target = (2*a+F(1,3))/(k+1)
            if direct:
                nodes=[a]+list(S)
                p=solve([[x**j for j in range(k+1)] for x in nodes],[target]+[0]*k)
                assert sum(p[j]*a**j for j in range(k+1))==target
                assert all(sum(p[j]*r**j for j in range(k+1))==0 for r in S)
            else:
                def at(x):
                    value=target
                    for r in S:
                        assert a-r!=0
                        value*=(x-r)/(a-r)
                    return value
                assert at(a)==target and all(at(r)==0 for r in S)
            n+=1
assert n==154
print(f"{n} exact nonmonotone head sets for the actual at-most-quadratic matching multiplier.")

raw=[F(2),F(-3),F(5),F(-7)]
n=0
for perm in permutations(range(4)):
    rows=[[],[]]
    for i,j in enumerate(perm):
        rows[j//2].append(i)
        if len(rows[j//2])==2:
            own=j//2
            break
    other=1-own
    x,y=rows[own]
    if direct:
        d=solve([[1,1],[raw[perm[x]],raw[perm[y]]]],[1,0])
    else:
        s,t=raw[perm[x]],raw[perm[y]]
        d=[t/(t-s),-s/(t-s)]
    assert sum(d)==1 and d[0]*raw[perm[x]]+d[1]*raw[perm[y]]==0
    seen=rows[other]
    u=1/raw[perm[seen[0]]] if seen else F(0)
    for last in (x,y):
        old=[F(int(perm[j]//2==other)) for j in range(last+1)]
        new=[(u*raw[perm[j]] if perm[j]//2==other else F(0)) for j in range(last+1)]
        if direct:
            taps=[F((last+1)*(j+3)-7,j+2) for j in range(last+1)]
            assert sum(r*s for r,s in zip(taps,old))==sum(r*s for r,s in zip(taps,new))
        else:
            assert old==new
    n+=1
assert n==24
print(f"{n} exact literal signed group interleavings: there is an actual prior supported match, not a physical fold.")
