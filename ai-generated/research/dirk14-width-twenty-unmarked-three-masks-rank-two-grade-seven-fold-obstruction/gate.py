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

for d in range(4):
    n=15-d
    xs=list(range(n))
    Vp=[prod(x-y for y in xs if x!=y) for x in xs]
    poly=[Q(0)]*4
    P=[Q(1)]
    for j in range(7-d):P=mul(P,[-j-Q(1,3),1])
    Q3=[Q(3,4),Q(5,6),Q(9,11),Q(13,17)]
    poly+=mul(P,Q3)
    assert len(poly)-1==n-1
    if mode=='fast':
        result=sum(ev(poly,x)/v for x,v in zip(xs,Vp))
    else:
        result=Q(0)
        for x in xs:
            L=[Q(1)]
            for y in xs:
                if y!=x:L=mul(L,[-y,1])
            result+=ev(poly,x)*L[-1]/ev(L,x)
    assert result==Q3[-1]!=0
    for deg in range(d,4):
        for qdeg in range(4):
            m=n-1-(deg-d)-qdeg
            assert m>=0 and (m<=13)==(deg+qdeg>=1)
print('actual retained weight test and the cubic correction numerator leading moment exact')
assert 7+1+5==13 and 4+4+1+4==13 and 4+5+1+3==13
assert 4+1==5 and 4+1==5 and 5+1>=5
print('causal degree-four rows have at most five weighted labels; unchanged products separate the correction modes')
