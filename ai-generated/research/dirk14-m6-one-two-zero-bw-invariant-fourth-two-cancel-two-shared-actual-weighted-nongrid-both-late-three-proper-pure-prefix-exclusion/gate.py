#!/usr/bin/env python3
"""Independent exact pure profile arithmetic in the two obstruction degrees."""
from fractions import Fraction as Q
from sys import argv
assert argv[1:] in ([],['direct'])
if argv[1:]:
    d=Q(1,6); delta=Q(1,2)
    l4,l5,l6=tuple((delta-Q(1,k+1))/d for k in (3,4,5))
    h,k1=delta,delta
    assert (h,k1,l4,l5,l6)==(Q(1,2),Q(1,2),Q(3,2),Q(9,5),2)
    assert (l5-l4)/6==Q(1,20)
    lead=delta-l6/6; marked=-delta+l5/6
    assert (lead,marked,lead+marked)==(Q(1,6),Q(-1,5),Q(-1,30))
else:
    from flint import fmpq_mpoly_ctx
    R=fmpq_mpoly_ctx.get(("y","z")); y,z=R.gens()
    D=y**3/6; d=y/2
    assert d*D==D*y/2 and d*y*D==D*y**2/2
    # Cross-multiplication against the true pure cubic on each actual row.
    assert d*y**3-y**4/4==D*(3*y/2)
    assert d*y**4-y**5/5==D*(9*y**2/5)
    assert d*y**5-y**6/6==D*(2*y**3)
    assert (9*y**2/5-y*3*y/2)/6==y**2/20
    assert d*y*(y-z)-(2*y**3-z*9*y**2/5)/6==y**3/6-z*y**2/5
    assert z**3/6-z*z**2/5==-z**3/30
print("Pure literal samples, exterior residual 1/20, and final nonzero cubic coefficient -1/30 checked.")

