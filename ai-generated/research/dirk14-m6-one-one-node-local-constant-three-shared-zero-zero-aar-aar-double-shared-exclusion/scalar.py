#!/usr/bin/env python3
"""Integer replay of the two actual products in a double-AAR common mark pair."""
from itertools import combinations
from math import isqrt

D=(1,-27,225,-825,1485,-1287,429)
L7=(-1,56,-756,4200,-11550,16632,-12012,3432)
assert tuple((j+1)*L7[j+1] for j in range(7))==tuple(56*a for a in D)
for p in (1237,202751,202987):
    assert p>13 and 429%p and all(p%i for i in range(2,isqrt(p)+1))
    def val(cs,x):
        a=0
        for q in reversed(cs): a=(a*x+q)%p
        return a
    def mul(a,b):
        out=[0]*(len(a)+len(b)-1)
        for i,x in enumerate(a):
            for j,y in enumerate(b): out[i+j]=(out[i+j]+x*y)%p
        return out
    inv=lambda a:pow(a%p,-1,p)
    grid=tuple(x for x in range(p) if val(D,x)==0)
    assert len(grid)==6 and 0 not in grid and 1 not in grid
    assert all(1-x in grid or (1-x)%p in grid for x in grid)
    rec=[429]
    for x in grid: rec=mul(rec,(-x,1))
    assert rec==[v%p for v in D]
    deriv=tuple(j*D[j] for j in range(1,7))
    C,S={},{}
    for a in grid:
        # Synthetic quotient D(t)/(t-a) and its fixed cardinal integral.
        q=[sum(D[k]*pow(a,k-j-1,p) for k in range(j+1,7))%p for j in range(6)]
        assert mul(q,(-a,1))==rec
        f=mul(q,(0,-1,1))
        S[a]=sum(f[k]*inv(k+1) for k in range(len(f)))%p
        assert S[a] and val(deriv,a) and val(L7,a)
        C[a]=a*(a-1)*inv(S[a])%p
        # Independent normalized shifted Legendre node formula cross-check.
        assert C[a] and C[a]*val(deriv,a)%p==56*val(L7,a)**2%p
    n=0
    for a,b in combinations(grid,2):
        U=lambda a,b:(a*(1-a))**3*(2*b-a)*(1-2*b+a)%p
        A,B=U(a,b),U(b,a)
        assert A and B
        d=(C[b]*A-C[a]*B)%p
        assert d
        # Independently clear the two cardinal-integral denominators.
        v=(b*(b-1)*S[a]*A-a*(a-1)*S[b]*B)%p
        assert v and v==d*S[a]*S[b]%p
        n+=1
    assert n==15
    print(p,"15 unordered actual shared-mark pairs, two genuine products differ (all missing triples and both argument orders)")
