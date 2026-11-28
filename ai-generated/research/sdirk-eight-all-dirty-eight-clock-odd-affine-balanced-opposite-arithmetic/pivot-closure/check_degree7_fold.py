#!/usr/bin/env python3
"""Eliminate the exact degree-seven true rank-loss field at one good place."""
import sys
from pathlib import Path
from sympy import primerange
from flint import fmpq_poly, fmpz_mod_mpoly_ctx, fmpz_mod_poly_ctx

sys.path.insert(0,str(Path(__file__).resolve().parent.parent))
import check_linear_fold as fold

poly= fmpq_poly([-219,-1263,-2052,-150,1100,-444,-48,8])
assert [(f.degree(),e) for f,e in poly.factor()[1]]==[(7,1)]
def hpoly(X):
    dd=X.to_dict()
    assert all(not int(s) and not int(p) for i,s,p in dd)
    if not dd:
        return fmpq_poly()
    return fmpq_poly([dd.get((i,0,0),0) for i in range(int(X.degrees()[0])+1)])
for q,e in fold.fac:
    if not q.degrees()[1]:
        assert hpoly(q).gcd(poly).degree()==0    # J0(h) is genuinely nonzero.
assert all(hpoly(q).gcd(poly).degree()==0 for q in fold.gh0)

def certify():
    for prime in primerange(11,500):
        M=fmpz_mod_mpoly_ctx.get(("s","p"),modulus=prime,ordering="lex")
        R=fmpz_mod_poly_ctx(prime)
        def ev(a0):
            return (int(a0.numerator)*pow(int(a0.denominator),-1,prime))%prime
        try:
            hp=R([ev(a0) for a0 in poly])
        except ValueError:
            continue
        if hp.degree()!=7:
            continue
        for hv,e in hp.roots():
            if e!=1:
                continue
            hval=int(hv)
            def hsub(X):
                out={}
                for (i,j,k),q in X.to_dict().items():
                    ij=(int(j),int(k))
                    out[ij]=(out.get(ij,0)+ev(q)*pow(hval,int(i),prime))%prime
                return M.from_dict({ij:q for ij,q in out.items() if q})
            def spoly(x):
                arr=[0]*(int(x.degrees()[0])+1) if x else []
                for (i,j),q in x.to_dict().items():
                    assert not int(j)
                    arr[int(i)]=int(q)
                return R(arr)
            try:
                if not all(hsub(x) for x in fold.gh0):
                    continue
                A,B=(spoly(hsub(x)) for x in (fold.off0,fold.off1))
                if A.degree()!=fold.off0.degrees()[1] or B.degree()!=fold.off1.degrees()[1]:
                    continue
                if A.gcd(B).degree()!=0:
                    continue
                C=spoly(hsub(fold.cur))
                if C.degree()!=10 or C.gcd(spoly(hsub(fold.lc))).degree()!=0:
                    continue
                D=hsub(fold.rootq)
                if D.degrees()[1]!=fold.rootq.degrees()[2]:
                    continue
                for i,j,P in fold.data_pol:
                    E=hsub(P)
                    if E.degrees()[1]!=P.degrees()[2]:
                        continue
                    W=spoly(D.resultant(E,"p"))
                    if W and C.gcd(W).degree()==0:
                        return prime,hval,(A.degree(),B.degree()),(i,j),W.degree()
            except ValueError:
                continue
    raise AssertionError("no simultaneous simple good place")

print("degree-seven field excluded: prime, h, off degrees, on minor, inner degree =",certify(),flush=True)
