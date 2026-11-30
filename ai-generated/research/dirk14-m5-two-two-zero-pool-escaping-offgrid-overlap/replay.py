#!/usr/bin/env python3
"""Fixed proper-clock primitive and no-half-knot certificates."""
from itertools import combinations,permutations
from math import lcm
from poly import *
try:
    from flint import fmpz_poly
except ImportError:
    fmpz_poly=None

EXPECTED={
    1237:(464,344,1206,330,1036),
    202751:(12103,201667,26099,73438,106886),
    202987:(45871,196947,37635,78163,19420),
}
def run(p,want):
    roots,_=grid(p)
    nohalf=[(2*u-a)%p for a,u in permutations(roots,2)]
    assert len(nohalf)==30 and all(nohalf)
    dd=lcm(*range(1,8))
    assert dd%p
    vals=[[] for _ in range(5)]
    for y in roots:
        rest=[v for v in roots if v!=y]
        for k in range(5):
            for xs in combinations(rest,k):
                f=product(([-v,1] for v in (0,y,*xs)),p)
                assert len(f)==k+3 and all(ev(f,v,p)==0 for v in (0,y,*xs))
                got=sum(c*pow(y,j+1,p)*inv(j+1,p) for j,c in enumerate(f))%p
                P=[0]+[c*(dd//(j+1)) for j,c in enumerate(f)]
                assert ev(P,y,p)==got*dd%p
                if fmpz_poly is not None:
                    assert int(fmpz_poly(P)(y))%p==got*dd%p
                assert got,(p,y,k,xs)
                vals[k].append(got)
    assert [len(v) for v in vals]==[6,30,60,60,30]
    out=tuple(prod(a)%p for a in vals)
    assert out==want
    print(f"{p}: 186 nonzero anchored primitives, bucket products {out}; 30 no-half-knot units {prod(nohalf)%p}.")
for p,w in EXPECTED.items():
    run(p,w)
print("Integral common-denominator Horner agrees"
      + (" with independent FLINT." if fmpz_poly else "."))
