#!/usr/bin/env python3
import sys
from fractions import Fraction as Q
import sympy as sy
x,s=sy.symbols('x s')
v=sy.symbols('v0:4')
V=x**4+sum(c*x**i for i,c in enumerate(v))
if sys.argv[1]=='fast':
    R=x*V.diff(x)+s/V.subs(x,0)*V
    assert R.subs(x,0)==s
    assert sy.expand((x*V).diff(x)+(s/V.subs(x,0)-1)*V-R)==0
else:
    z=[Q(-5),Q(-2),Q(1),Q(4)]
    V=sy.prod(x-i for i in z)
    for s in [Q(1),Q(-5),Q(V.subs(x,0))]:
        points=[(Q(0),s)]+[(i,i*V.diff(x).subs(x,i)) for i in z]
        R=sy.interpolate(points,x)
        assert sy.expand(R-(x*V.diff(x)+s/V.subs(x,0)*V))==0
        JR=sy.integrate(R,(x,0,x))
        JV=sy.integrate(V,(x,0,x))
        assert sy.expand(JR-(x*V+(s/V.subs(x,0)-1)*JV))==0
z=list(map(Q,[-5,-2,1,4]))
for c in map(Q,[-1,0,5]):
    vals=[c*(2-3*i) for i in z]
    aff=sy.interpolate(list(zip(z,vals)),x)
    assert sy.degree(aff,x)<=1
    for r in map(Q,[-9,2,3,7]):
        assert r*sy.prod(r-i for i in z)
        if c==0:assert aff.subs(x,r)==0
print('actual marked interpolant and the nonzero late fifth paired primitive checked')
