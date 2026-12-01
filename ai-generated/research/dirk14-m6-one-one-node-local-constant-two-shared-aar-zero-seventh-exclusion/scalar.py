#!/usr/bin/env python3
"""Independent fixed affine-reciprocal gate in the pure-seventh proof."""
from itertools import combinations
from math import isqrt

D=(1,-27,225,-825,1485,-1287,429)
for p in (1237,202751,202987):
    assert p>13 and 429%p and all(p%i for i in range(2,isqrt(p)+1))
    inv=lambda a:pow(a%p,-1,p)
    def val(cs,t):
        u=0
        for c in reversed(cs):u=(u*t+c)%p
        return u
    roots=tuple(t for t in range(p) if val(D,t)==0)
    assert len(roots)==6 and 0 not in roots and 1 not in roots
    assert {(1-t)%p for t in roots}==set(roots)
    reconstruct=[429]
    for x in roots:
        out=[0]*(len(reconstruct)+1)
        for i,a in enumerate(reconstruct):
            out[i]=(out[i]-x*a)%p
            out[i+1]=(out[i+1]+a)%p
        reconstruct=out
    assert reconstruct==[a%p for a in D]
    k=0
    for a,b in combinations(roots,2):
        H=(a*a+b*b-4*a*b)%p
        assert H and a*b*(a+b)%p
        z=-a*b*(a+b)*inv(H)%p
        assert z and z not in roots
        ph=lambda t:(3*t**4-4*(a+b)*t**3+6*a*b*t*t)*inv(12)%p
        A,B,Z=ph(a),ph(b),ph(z)
        assert A and B and Z
        y1,y2,y3=a*inv(A)%p,b*inv(B)%p,z*inv(Z)%p
        f=((z-a)*(y2-y1)-(b-a)*(y3-y1))%p
        assert f
        # Independently clear the two divided differences at all three sites.
        g=((z-a)*(b*A-a*B)*Z-(b-a)*(z*A-a*Z)*B)%p
        assert g and f*A*B*Z%p==g
        assert ((y3-y2)*inv(z-b)-(y2-y1)*inv(b-a))%p!=0
        k+=1
    assert k==15
    print(p,"15 fixed proper pairs: affine reciprocal gate fails (direct divided differences and independent clearing)")
