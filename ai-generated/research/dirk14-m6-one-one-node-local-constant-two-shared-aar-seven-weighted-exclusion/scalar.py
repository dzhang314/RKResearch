#!/usr/bin/env python3
"""Independent fixed three-clock and integer two-row contact certificates."""
from itertools import combinations
from math import isqrt

D=(1,-27,225,-825,1485,-1287,429)
def prod(f,g,p=None):
    out=[0]*(len(f)+len(g)-1)
    for i,a in enumerate(f):
        for j,b in enumerate(g):out[i+j]+=a*b
    return out if p is None else [a%p for a in out]
# Exact normalized live-index 3 coefficient determinant, not a modular assertion.
U5=(0,0,10,-10,3); V5=(2,3)
U6=(0,0,20,-15,0,2); V6=(5,8,2)
A,B=prod(U5,V6),prod(U6,V5)
assert [a-b for a,b in zip(A,B)]==[0,0,10,0,0,0,0]
print("integer two-row determinant = 10 R^2 (explicit coefficient convolution)")

for p in (1237,202751,202987):
    assert p>13 and 429%p and all(p%i for i in range(2,isqrt(p)+1))
    inv=lambda a:pow(a%p,-1,p)
    def val(c,t):
        u=0
        for a in reversed(c):u=(u*t+a)%p
        return u
    roots=tuple(t for t in range(p) if val(D,t)==0)
    assert len(roots)==6 and 0 not in roots and 1 not in roots
    assert {(1-t)%p for t in roots}==set(roots)
    rec=[429]
    for t in roots:rec=prod(rec,(-t,1),p)
    assert rec==[c%p for c in D]
    n=0
    for a,b in combinations(roots,2):
        H=(a*a+b*b-4*a*b)%p
        assert H and a*b*(a+b)%p
        z=-a*b*(a+b)*inv(H)%p
        assert z and z not in roots
        X=(a,b,z)
        y={t:(3*t**3-4*(a+b)*t*t+6*a*b*t)*inv(12)%p for t in X}
        assert all(y[t] for t in X)  # these are phi(t)/t
        # Rational-shift identity with two possible poles would make y quadratic square.
        coeff=[0,0,0]
        for r in X:
            s,t=(j for j in X if j!=r)
            c=y[r]*inv((r-s)*(r-t))%p
            coeff=[(u+c*v)%p for u,v in zip(coeff,(s*t,-s-t,1))]
        f0,f1,f2=coeff
        assert f2 and (f1*f1-4*f0*f2)%p
        b1=(y[b]-y[a])*inv(b-a)%p
        z1=(y[z]-y[b])*inv(z-b)%p
        c2=(z1-b1)*inv(z-a)%p
        c1=(b1-(a+b)*c2)%p
        c0=(y[a]-a*c1-a*a*c2)%p
        assert tuple(coeff)==(c0,c1,c2)
        assert all(val(coeff,t)==y[t] for t in X)
        # First live index 5 would make the actual reciprocal y affine.
        Ya,Yb,Yz=(inv(y[t]) for t in X)
        rec1=((z-a)*(Yb-Ya)-(b-a)*(Yz-Ya))%p
        rec2=((z-a)*(y[a]-y[b])*y[z]-(b-a)*(y[a]-y[z])*y[b])%p
        assert rec1 and rec2 and rec1*y[a]*y[b]*y[z]%p==rec2
        n+=1
    assert n==15
    print(p,"15 fixed AAR pairs: no quadratic square and no affine reciprocal on the actual a,b,z")
