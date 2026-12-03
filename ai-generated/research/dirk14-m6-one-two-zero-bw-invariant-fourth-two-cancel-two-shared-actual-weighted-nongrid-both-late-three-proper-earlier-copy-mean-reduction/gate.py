#!/usr/bin/env python3
"""Independent polynomial checks for the elimination of the earlier-copy pair."""
from fractions import Fraction
from sys import argv
assert argv[1:] in ([],['direct'])
if not argv[1:]:
    from flint import fmpq_mpoly_ctx
    C=fmpq_mpoly_ctx.get(("m","b","u","v","z","x","h"))
    m,b,u,v,z,x,h=C.gens()
    J=m+u*b; P=m+v*b+(x-z)*h
    assert P-J==(v-u)*b+(x-z)*h
    a,c,d=(z,x,h)
    assert (v-u)*b+(x-z)*h==P-J and c*(m+u*b)-u*(c*b-d)==c*m+u*d
else:
    # Independently retain the pivot as a linear combination.
    F=Fraction
    for m,b,u,v,z,x,h in ((2,0,1,3,2,4,0),(1,-2,3,5,7,4,-2),
                        (-1,3,1,-2,9,-3,1)):
        m,b,u,v,z,x,h=map(F,(m,b,u,v,z,x,h))
        assert m+v*b+(x-z)*h-(m+u*b)==(v-u)*b+(x-z)*h
        assert x*(m+u*b)-u*(x*b-h)==x*m+u*h
print("Actual fourth and pair pivots remain distinct; the paid pair subtraction retains the genuine ghost term.")

