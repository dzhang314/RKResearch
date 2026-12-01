#!/usr/bin/env python3
"""A fixed fourth primitive guard for arbitrary repeated proper amplitudes."""
from fractions import Fraction
from itertools import permutations
from math import isqrt,prod
from os import environ
try:
    if environ.get("RK_DIRK14_STDLIB_ONLY"): raise ImportError
    from flint import fmpz_mod_poly_ctx
except ImportError:
    fmpz_mod_poly_ctx=None
if environ.get("RK_DIRK14_REQUIRE_FLINT"): assert fmpz_mod_poly_ctx is not None

D=(1,-27,225,-825,1485,-1287,429)
def evalp(f,x,p):
    z=0
    for c in reversed(f): z=(x*z+c)%p
    return z
def hull(nodes):
    f=[1]
    for r in nodes:
        g=[0]*(len(f)+1)
        for j,c in enumerate(f):
            g[j]-=r*c
            g[j+1]+=c
        f=g
    return f
def red(f,p):
    t=Fraction(f)
    return t.numerator*pow(t.denominator,-1,p)%p
def J(f,r,k,p):
    v=sum(c*pow(r,i+1+k,p)*pow(i+1+k,-1,p) for i,c in enumerate(f))%p
    q=sum(Fraction(c*r**(i+1+k),i+1+k) for i,c in enumerate(f))
    assert v==red(q,p)
    return v
for p in (1237,1361,202751,202987):
    assert 429%p and all(p%d for d in range(2,isqrt(p)+1))
    R=tuple(r for r in range(p) if evalp(D,r,p)==0)
    assert len(R)==6 and 0 not in R and 1 not in R
    assert [429*x%p for x in hull(R)]==[x%p for x in D]
    C=fmpz_mod_poly_ctx(p) if fmpz_mod_poly_ctx else None
    all_rows,zeros=[],[]
    for u,v in permutations(R,2):
        den=(u*u+v*v-4*u*v)%p
        assert den and (u+v)%p
        tau=(-u*v*(u+v)*pow(den,-1,p))%p
        aa,bb,cc=u+v,u*u-4*u*v,u*u*v
        for d in R:
            if d in (u,v): continue
            f=hull((u,v,d))
            direct,quad=[],[]
            for r in (u,v,d):
                A,B=J(f,r,2,p),J(f,r,1,p)
                direct.append((A-tau*B)%p)
                z=(aa*A*A+bb*A*B+cc*B*B)%p
                if C is not None:
                    ai=pow(aa,-1,p)
                    assert (aa*int(C([cc*ai,bb*ai,1]).resultant(C([A,-B]))))%p==z
                quad.append(z)
            # Two chronological placements of the quadratic moving clock.
            all_rows.extend((direct,quad,quad))
            for j,entry in enumerate(direct):
                if not entry: zeros.append((u,v,d,j))
            assert all(quad)
    assert len(all_rows)==360
    if p==1237:
        assert sorted(zeros)==[(803,1054,507,0),(1054,803,507,1)]
        print("1237: diagnostic residue zeros for two ordered placements, not used for lifting.")
    else:
        assert not zeros
    print(f"{p}: 360 entries, 600 represented assignments, products {[prod(ns)%p for ns in zip(*all_rows)]}")
print("Direct modular and Fraction specialization agree."+
      (" Independent FLINT quadratic resultants agree." if fmpz_mod_poly_ctx else " Standard library only."))
