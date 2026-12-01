#!/usr/bin/env python3
"""Stdlib verification of the fixed proper-mass guard in both orientations."""
from itertools import permutations
from math import isqrt

D=(1,-27,225,-825,1485,-1287,429)
for p in (1237,202751,202987):
    assert p>13 and 429%p and all(p%i for i in range(2,isqrt(p)+1))
    def mult(a,b):
        v=[0]*(len(a)+len(b)-1)
        for i,x in enumerate(a):
            for j,y in enumerate(b):v[i+j]=(v[i+j]+x*y)%p
        return tuple(v)
    def value(a,x):
        t=0
        for c in reversed(a):t=(t*x+c)%p
        return t
    def product(roots):
        v=(1,)
        for s in roots:v=mult(v,(-s,1))
        return v
    def atint(a,x):return value((0,)+tuple(c*pow(i+1,-1,p)%p for i,c in enumerate(a)),x)
    grid=tuple(x for x in range(p) if value(D,x)==0)
    assert len(grid)==6 and 0 not in grid and 1 not in grid and {(1-x)%p for x in grid}==set(grid)
    assert tuple(429*j%p for j in product(grid))==tuple(j%p for j in D)
    weights={};cards={}
    for y in grid:
        base=product(x for x in grid if x!=y)
        v=value(base,y);assert v
        t=atint(mult((0,-1,1),base),1)*pow(y*(y-1)*v%p,-1,p)%p
        assert t
        weights[y]=t
        ic=mult((0,1),base)
        cards[y]=tuple(c*pow(y*v%p,-1,p)%p for c in ic)
        assert all(value(cards[y],x)==int(y==x) for x in (0,)+grid)
    count=0
    for u,y in permutations(grid,2):
        L=product(d for d in grid if d not in (u,y))
        J=atint(mult((0,-u,1),L),u)
        assert J and J==atint(mult((0,1),product(d for d in grid if d!=y)),u)
        Iu=atint(cards[(1-u)%p],1-y)
        assert Iu and weights[y]*Iu%p==weights[u]*atint(cards[y],u)%p
        assert J*weights[u]%p==y*(y-u)*value(L,y)*weights[y]*Iu%p
        count+=1
    assert count==30
    print(p,"30 fixed nonzero J1(Lambda) guards with independent reflected-mass identity")
