#!/usr/bin/env python3
"""Both algebraic regular branches, three actual mixed pure-fourth exclusions."""
from itertools import permutations
from math import isqrt
from flint import nmod_poly,fq_default_poly_ctx,fmpz_mod_poly_ctx
D=(1,-27,225,-825,1485,-1287,429)
for p in (1237,202751,202987):
    assert p>13 and 429%p and all(p%i for i in range(2,isqrt(p)+1))
    nd=nmod_poly(list(D),p);Y=nmod_poly([0,1],p)
    grid=tuple(t for t in range(p) if int(nd(t))==0)
    assert len(grid)==6 and 0 not in grid and 1 not in grid
    assert {(1-t)%p for t in grid}==set(grid)
    d=nmod_poly([429],p)
    for t in grid:d*=Y-t
    assert d==nd
    L=fq_default_poly_ctx(p,2)
    f=fmpz_mod_poly_ctx(p)(list(map(int,L.base_field().modulus().coeffs())))
    assert f.degree()==2 and f.is_monic() and f.is_irreducible()
    X,O,Z=L([0,1]),L([1]),L([])
    o,v=O[0],Z[0]
    I=lambda f:L([0]+[a/(o*(j+1)) for j,a in enumerate(f)])
    count=0
    for rb,rz in permutations(grid,2):
        b,z=o*rb,o*rz
        q=(b+z)*X*X+(b*b-4*b*z)*X+z*b*b
        assert q.degree()==2 and q[2]!=v
        roots=q.roots();rec=L([q[2]])
        assert sum(m for a,m in roots)==2
        for a,ma in roots:
            assert q(a)==v
            rec*=(X-a)**ma
            assert a!=v and all(a!=o*t for t in grid)
            H=a*a+b*b-4*a*b
            assert H!=v and H*z+a*b*(a+b)==v
            p3=X*(X-a)*(X-b);ph=I(p3);px=I(X*p3)
            assert all(ph(t)!=v for t in (a,b,z))
            f0=(2*a-b)*(2*b-a);assert f0!=v
            e1=(px(b)/ph(b)-px(a)/ph(a))/(b-a);e0=px(a)/ph(a)-a*e1
            assert e0==a*b*(a+b)/(5*f0) and e1==-6*(a-b)**2/(5*f0)
            assert all(px(t)==ph(t)*(e0+e1*t) for t in (a,b,z))
            p4=(X-z)*p3
            assert e0!=z  # numeric zero is not an earlier weighted clock
            for r in (b,z):
                assert e0+e1*r!=z
                assert I(p4)(r)==ph(r)*(e0+e1*r-z)!=v
            count+=ma
        assert rec==q
    assert count==60
    print(p,"60 mixed quadratic branches, all 180 separate pure fourth tests fail")
