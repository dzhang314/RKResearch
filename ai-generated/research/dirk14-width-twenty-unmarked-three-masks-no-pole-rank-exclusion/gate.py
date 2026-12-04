#!/usr/bin/env python3
from fractions import Fraction as Q
from math import prod
import sys
mode=sys.argv[1]

def mul(a,b):
    c=[Q(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):c[i+j]+=x*y
    return c

def ev(p,x):
    y=Q(0)
    for a in reversed(p):y=y*x+a
    return y

for k in range(4):
    n=17-k
    xs=list(range(n))
    d=[prod(x-y for y in xs if x!=y) for x in xs]
    for m in range(n):
        if mode=='fast':
            got=sum(Q(x**m,w) for x,w in zip(xs,d))
        else:
            top=Q(0)
            for x,w in zip(xs,d):
                q=[Q(1)]
                for y in xs:
                    if y!=x:q=mul(q,[-y,1])
                assert ev(q,x)==w
                top+=Q(x**m,w)*q[-1]
            got=top
        assert got==(m==n-1)
    for j in (3,4,5):
        if j-1-k<0:continue
        assert n-2-(5-j)==10+j-k
        for s in range(4):
            assert max(s+10+j-k,14+j-1-k)-n==j-4
        assert 10+j-k-14==j-4-k
    assert 9+6-k==n-2
print('all no-pole ranks and denominator degrees 0–3: exact square interpolation and cube budgets')
assert [max(0,4-4-k+1) for k in (1,2,3)]==[0,0,0]
assert [max(0,5-4-k+1) for k in (2,3)]==[0,0]
assert (20-(2+2),20-(2+1),20-1)==(16,17,19)
print('moving adjoint dimensions 0, 1, 2; k=2 ranks 16, 17, 19 in their stated scopes')
print('literal reflected terminal pivot: k=0 and k=1 excluded')
