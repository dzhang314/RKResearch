#!/usr/bin/env python3
"""Fixed AAR exclusions in the two possible nontrivial reciprocal moment cases."""
from itertools import combinations, permutations
from math import isqrt, prod

D=(1,-27,225,-825,1485,-1287,429)
for p in (1237,202751,202987):
    assert p>13 and 429%p and all(p%i for i in range(2,isqrt(p)+1))
    inv=lambda x:pow(x%p,-1,p)
    def val(f,x):
        y=0
        for a in reversed(f):y=(y*x+a)%p
        return y
    def mul(f,g):
        v=[0]*(len(f)+len(g)-1)
        for i,a in enumerate(f):
            for j,b in enumerate(g):v[i+j]=(v[i+j]+a*b)%p
        return v
    def determinant(a):
        n=len(a)
        return sum((-1)**sum(perm[i]>perm[j] for i,j in combinations(range(n),2))*
                   prod(a[i][perm[i]] for i in range(n))
                   for perm in permutations(range(n)))%p
    roots=tuple(x for x in range(p) if val(D,x)==0)
    assert len(roots)==6 and 0 not in roots and 1 not in roots
    assert {(1-x)%p for x in roots}==set(roots)
    rec=[429]
    for a in roots:rec=mul(rec,(-a,1))
    assert rec==[a%p for a in D]
    count=0
    for a,b in combinations(roots,2):
        den=(a*a+b*b-4*a*b)%p
        assert den and a*b*(a+b)%p
        z=-a*b*(a+b)*inv(den)%p
        ts=(a,b,z)
        assert z!=0 and z not in roots
        phi=lambda t:(t**4*inv(4)-(a+b)*t**3*inv(3)+a*b*t*t*inv(2))%p
        assert all(phi(t) for t in ts)
        y={t:t*inv(phi(t))%p for t in ts}
        al,ga,de=-(a+b+z)%p,(a*b+(a+b)*z)%p,-a*b*z%p
        assert [de,ga,al,1]==mul(mul((-a,1),(-b,1)),(-z,1))
        # k=3: the genuine reciprocal data cannot be affine.
        assert determinant([[1,t,y[t]] for t in ts])
        # k=2: augmented system in m+n, mn, and reciprocal scale.
        rows=[[t+al,-1,y[t],t*t+al*t+ga] for t in ts]
        rows.append([-ga,al,0,-de])
        assert determinant(rows)
        # Independent three-value interpolation and actual h2 check.
        Y=[0,0,0]
        for t in ts:
            s,u=(v for v in ts if v!=t)
            piece=mul((-s,1),(-u,1))
            c=y[t]*inv((t-s)*(t-u))%p
            Y=[(v+c*w)%p for v,w in zip(Y,piece)]
        assert all(val(Y,t)==y[t] for t in ts) and Y[2]
        S=(al-Y[1]*inv(Y[2]))%p
        N=(Y[0]*inv(Y[2])-ga+S*al)%p
        hh=mul((de,ga,al,1),(N,-S,1))
        assert hh[4]==Y[1]*inv(Y[2])%p and hh[3]==Y[0]*inv(Y[2])%p
        assert hh[2]==(de-S*ga+N*al)%p!=0
        count+=1
    assert count==15
    print(p,"15 actual fixed marked pairs; reciprocal affine and h2 cases fail by exact determinants and independent interpolation")
