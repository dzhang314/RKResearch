#!/usr/bin/env python3
"""Independent integer arithmetic for literal all-marked triples and AAR guards."""
from itertools import permutations
from math import isqrt

D=(1,-27,225,-825,1485,-1287,429)
for p in (1237,202751,202987):
    assert p>13 and 429%p and all(p%i for i in range(2,isqrt(p)+1))
    def val(c,x):
        s=0
        for a in reversed(c):s=(s*x+a)%p
        return s
    grid=tuple(x for x in range(p) if val(D,x)==0)
    assert len(grid)==6 and 0 not in grid and 1 not in grid
    # Reconstruct the complete factorization instead of just counting hits.
    c=[429]
    for x in grid:
        b=[0]*(len(c)+1)
        for i,a in enumerate(c):
            b[i]=(b[i]-x*a)%p
            b[i+1]=(b[i+1]+a)%p
        c=b
    assert c==[a%p for a in D]
    nn=0
    for a,b,z in permutations(grid,3):
        assert (z*(a*a+b*b-4*a*b)+a*b*(a+b))%p
        nn+=1
    assert nn==120
    rr=0
    for a,b in permutations(grid,2):
        den=(a*a+b*b-4*a*b)%p
        assert den
        assert a*b*(a+b)*(2*b-a)*(2*a-b)*(3*a*a-7*a*b+3*b*b)%p
        z=(-a*b*(a+b)*pow(den,-1,p))%p
        assert z and z not in grid
        assert (3*z**4-4*(a+b)*z**3+6*a*b*z*z)%p
        rr+=1
    assert rr==30
    print(p,"120 distinct AAA triples excluded; 30 ordered AAR rational profiles and pure guards checked")
