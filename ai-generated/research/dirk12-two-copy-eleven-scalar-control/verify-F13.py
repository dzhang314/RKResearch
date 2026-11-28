#!/usr/bin/env python3
"""Independent balanced-word replay for the literal two-copy F13 tableau."""
from functools import lru_cache
from itertools import combinations_with_replacement,product
from pathlib import Path
from sys import argv
from math import prod,gcd
import json
J=json.loads(Path(argv[1] if len(argv)>1 else 'tableau18-F13.json').read_text())
A,b=J['A'],J['b']; k=len(A)
p=J['p']; assert p in {13**j for j in range(1,7)}
assert J['p']>0 and J['order']==12 and k==len(b)==18 and all(len(a)==k for a in A)
assert all(not any(a[i+1:]) for i,a in enumerate(A))
assert (A[0][0],A[1][1]%13)==(0,1)
def dot(A,v):return sum(a*b for a,b in zip(A,v,strict=True))%p
@lru_cache(None)
def partitions(n,least=1):
    if not n:return ((),)
    return tuple((j,*v) for j in range(least,n+1) for v in partitions(n-j,j))
@lru_cache(None)
def trees(n):
    ans=[]
    for v in partitions(n-1):
        groups=[]
        for k in sorted(set(v)):
            groups.append(tuple(combinations_with_replacement(trees(k),v.count(k))))
        for pack in product(*groups):
            ans.append('('+''.join(z for y in pack for z in y)+')')
    assert len(ans)==len(set(ans))
    return tuple(ans)
@lru_cache(None)
def children(t):
    ans=[]; d=0; i=1
    for j in range(1,len(t)-1):
        d+=(1 if t[j]=='(' else -1)
        if not d:
            ans.append(t[i:j+1]);i=j+1
    assert i==len(t)-1
    return tuple(ans)
@lru_cache(None)
def Phi(t):
    return tuple(prod(a[j] for a in map(tap,children(t)))%p for j in range(k))
@lru_cache(None)
def tap(t):return tuple(dot(a,Phi(t)) for a in A)
@lru_cache(None)
def density(t):return len(t)//2*prod(density(s) for s in children(t))
for n,num in enumerate((1,1,2,4,9,20,48,115,286,719,1842,4766),1):
    T=trees(n);assert len(T)==num
    for t in T:assert (density(t)*dot(b,Phi(t)))%p==1,t
    print(n,len(T))
v='('+'()'*12+')'
h=(density(v)*dot(b,Phi(v))-1)%p
assert density(v)==13 and gcd(h,p)==1 and h%13==12
print('All 7813 exact conditions pass. Size-13 bush residue',h,'is a unit modulo',p)
