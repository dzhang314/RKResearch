#!/usr/bin/env python3
from fractions import Fraction as Q
from math import prod
import sys
mode=sys.argv[1]
for d in (1,2,3):
    n=14-d
    xs=list(range(n))
    power=(7-d)+2+4
    assert power==n-1 and power==(7-d)+6
    if mode=='fast':
        v=sum(Q(x**power,prod(x-y for y in xs if y!=x)) for x in xs)
    else:
        v=Q(0)
        for x in xs:
            coeff=[Q(1)]
            for y in xs:
                if y==x:continue
                q=[Q(0)]*(len(coeff)+1)
                for j,c in enumerate(coeff):
                    q[j]-=y*c
                    q[j+1]+=c
                coeff=q
            v+=Q(x**power)*coeff[-1]/sum(a*x**i for i,a in enumerate(coeff))
    assert v==1
for xs in ((Q(0),Q(2),Q(4)),(Q(-5,3),Q(1))):
    assert prod(xs[j]-xs[i] for i in range(len(xs)) for j in range(i+1,len(xs)))
print('rank three: moment top degree for the unchanged correction and true beta witnesses')
assert 4+4+1+4==13 and 4+5+1+3==13 and 8+2<=13
print('unchanged grade-four pool tests and physical causal suffix moment budgets exact')
