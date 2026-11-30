#!/usr/bin/env python3
"""Exact integer dispatch and rational two-detector Hermite checks."""
from fractions import Fraction as Q
from itertools import product

def mul(a,b):
    c=[0]*(len(a)+len(b)-1)
    for i,u in enumerate(a):
        for j,v in enumerate(b): c[i+j]+=u*v
    return c

def J(a): return [0]+[Q(v,i+1) for i,v in enumerate(a)]
def at(p,x): return sum(v*x**i for i,v in enumerate(p))

pairs=[(z,r,rd) for z in range(1,4) for r in range(2,5) for rd in range(6,13)
       if r==5-z and rd>=r+6 and 2*rd+1<=19]
assert pairs==[(2,3,9),(3,2,8),(3,2,9)]
quartic_silent=[(z,r,rd) for z,r,rd in pairs if 2*rd+2<=19]
assert quartic_silent==[(3,2,8)]
shapes=[d for d in product((2,3),repeat=8) if sum(d)+2<=19]
assert len(shapes)==9
assert all(sum(x==3 for x in shape)<=1 for shape in shapes)
print('zero-pooled integer cases',pairs,'after fourth silence',quartic_silent)
print('ordered dirty block signatures',len(shapes),'maximum triple count',1)
for a,t in product((-3,-1,1,2,5),repeat=2):
    if a==t: continue
    H=mul([0,1],mul([-a,1],[-t,1]))
    f,g=J(H),J([0]+H)
    got=at(f,a)*at(g,t)-at(f,t)*at(g,a)
    assert got==Q(a**3*t**3*(a-t)**3,120)
    assert got
print('two-debut exact Hermite determinant on 20 signed rational pairs')
