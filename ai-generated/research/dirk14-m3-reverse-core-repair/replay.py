#!/usr/bin/env python3
from fractions import Fraction as Q
from itertools import product
for c0,c1,a in product((-2,0,3),(-1,0,2),(-3,1,2)):
    u,v=Q(c0)-Q(c1,a),Q(c1,a)
    assert u+v==c0 and v*a==c1
    assert v*a*a==c1*a
for a,b,t,g in product((-3,1,2),(3,4),(-2,0,4),(-1,0,3)):
    rs=[0,a,b]
    w=[Q(g)*Q(t-u,t0-u)*Q(t-v,t0-v)
       for t0 in rs for u,v in [[r for r in rs if r!=t0]]]
    assert all(sum(x*r**k for x,r in zip(w,rs))==g*t**k for k in range(3))
    assert Q(g*t,a)*a**2-g*t*t==g*t*(a-t)
assert [(j,j-3,j-2) for j in range(3,6)]==[(3,0,1),(4,1,2),(5,2,3)]
print('causal scalar moments, exactly affine cubic residue and degree windows OK')
