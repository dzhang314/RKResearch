#!/usr/bin/env python3
"""Two exact small controls for signed spectral masses and causal first mismatch."""
from fractions import Fraction as F
from itertools import product, permutations
import sys

assert sys.argv[1:] in ([],["fast"],["direct"])
direct=sys.argv[1:]==["direct"]
def dot(x,y): return sum(a*b for a,b in zip(x,y))

n=0
for t,s,a,b in product([-3,-1,0,2],[-2,0,1,4],[-4,-1,3],[-3,2,5]):
    if t==s:
        continue
    t,s,a,b=map(F,(t,s,a,b))
    m=[a*t**j+b*s**j for j in (1,2,3)]
    if direct:
        # Eliminate the two leading moments and then insert their exact masses.
        be=(m[1]-t*m[0])/(s*(s-t)) if s else b
        al=(m[1]-s*m[0])/(t*(t-s)) if t else a
        value=al*be*t*s*(t-s)**2
    else:
        value=a*b*(t*s**3+s*t**3-2*t*t*s*s)
    assert m[0]*m[2]-m[1]**2==value==a*b*t*s*(t-s)**2
    n+=1
assert n==135
print(f"{n} signed two-eigenvalue exact controls, including eigenvalue zero and negative masses.")

u=[F(2),F(1),F(3,2),F(-3,4),F(7,3),F(5,6)]
first_counts=[0,0]
for perm in permutations(range(6)):
    groups=[[],[]]
    for j,k in enumerate(perm):
        groups[k//3].append(j)
        if len(groups[k//3])==2:
            own=k//3
            break
    other=1-own
    first_counts[own]+=1
    a,b=groups[own]
    u0,u1=u[perm[a]],u[perm[b]]
    if direct:
        # Eliminate l1=1-l0 from l0*u0+l1*u1=0.
        l0=-u1/(u0-u1)
        det=[l0,1-l0]
    else:
        det=[u1/(u1-u0),-u0/(u1-u0)]
    assert sum(det)==1 and dot(det,[u0,u1])==0
    assert dot(det,[-u0,-u1])==0
    seen=groups[other]
    assert len(seen)<=1
    coeff=1/u[perm[seen[0]]] if seen else F(0)
    X=[F(int(k//3==other)) for k in perm]
    Y=[coeff*u[k] if k//3==other else F(0) for k in perm]
    assert X[:j+1]==Y[:j+1]
    for i in (a,b):
        if direct:
            row=[F((i+1)**2+2*(r+1),3+r) if r<=i else F(0) for r in range(6)]
            assert dot(row,X)==dot(row,Y)
        else:
            assert all(X[r]-Y[r]==0 for r in range(i+1))
            row=[F((i+1)**2+2*(r+1),3+r) for r in range(i+1)]
            assert not dot(row,[X[r]-Y[r] for r in range(i+1)])
assert first_counts==[360,360]
print("720 raw interleavings of two nonliteral groups: exact first mismatch and triangular prior match in both orientations.")
