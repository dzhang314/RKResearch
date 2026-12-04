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
    T=[Q(2,7),Q(5,4)]
    P=[Q(1)]
    for j in range(7-d):P=mul(P,[-j-Q(1,3),1])
    linear=[Q(0)]*6+mul(P,T)
    assert len(linear)-1==n-1 and linear[-1]==T[-1]
    constant=[Q(0)]*(n-3)+[Q(7,5)]
    for poly,known in ((linear,T[-1]),([Q(0),Q(0)]+constant,Q(7,5))):
        if mode=='fast':
            value=sum(ev(poly,x)/prod(x-y for y in xs if y!=x) for x in xs)
        else:
            top=Q(0)
            for x in xs:
                L=[Q(1)]
                for y in xs:
                    if x!=y:L=mul(L,[-y,1])
                top+=ev(poly,x)*L[-1]/ev(L,x)
            value=top
        assert value==known!=0
    for degS in range(d,4):
        degreeZ=15-d-degS
        assert (degreeZ<=n-3)==(degS==3)
print('both actual numerator degrees yield a nonzero unchanged grade-ten product')

assert max(4,6)<=9 and 4+6==10
assert 10+1<=13
assert [18-j for j in (16,17)]==[2,1]
assert [18-j for j in (17,18)]==[1,0]
print('preserved-stage row and weight budgets: two possible modes, at most one weight direction')
