#!/usr/bin/env python3
from fractions import Fraction as Q
from itertools import product
import sys

direct=sys.argv[1]=='direct'
if direct:
    table=[m.count(1) for m in product(range(3),repeat=9)
           if m.count(0)<=4 and m.count(2)<=4]
    assert min(table)==1
else:
    assert min(9-p-q for p,q in product(range(5),repeat=2))==1
for h,d in product(range(2),repeat=2):
    n=2+h+1+d
    # Prefixes are disjoint; if present each literal pivot is unavailable to either.
    assert [m for m in range(n+1) if m+h+d<=n] == [0,1,2,3]

if direct:
    # Indep. solve the divided affine relation at rational x, then clear:
    # the cleared polynomial identity has degree at most 6 in x.
    for x in map(Q,range(3,16)):
        q=x*x-4*x+1
        y=-x*(x+1)/q
        z=(5*(1-2*x)*(2-x)*y+x*(x+1))/(6*(1-x)**2)
        assert 2*(x-1)**2*q*z==-x*(x+1)*(3*x*x-7*x+3)
else:
    # Exact expansion after substituting q*y=-x*(x+1), canceling x(x+1):
    # q - 5(1-2x)(2-x) is -3(3x²-7x+3).
    def mul(a,b):
        r=[0]*(len(a)+len(b)-1)
        for i,u in enumerate(a):
            for j,v in enumerate(b): r[i+j] += u*v
        return r
    q=[1,-4,1]
    den=mul([1,-2],[2,-1])
    assert [a-5*b for a,b in zip(q,den)] == [-9,21,-9]
    assert mul([-9,21,-9],[0,1,1]) == mul([-3],[0,3,-4,-4,3])

print('Two actual fifth prefixes: at least one common-live intervening label and at most three visible θ raws.')
print('Exact affine invisible-before-fourth clock; four actual carrier/pivot counts.')
