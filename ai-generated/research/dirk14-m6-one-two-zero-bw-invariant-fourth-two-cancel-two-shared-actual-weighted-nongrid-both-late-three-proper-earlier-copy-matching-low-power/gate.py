#!/usr/bin/env python3
from fractions import Fraction as Q
from sys import argv
assert argv[1:] in ([],['direct'])
if argv[1:]:
    for k in (1,2):
        assert (Q(1,k+2)-Q(1,k+1))/6==(-Q(1,36),-Q(1,72))[k-1]
        assert (Q(1,k+2)-Q(1,k+3))== (Q(1,12),Q(1,20))[k-1]
        assert (Q(1,k+1)-Q(1,k+2))== (Q(1,6),Q(1,12))[k-1]
else:
    from flint import fmpq_mpoly_ctx
    C=fmpq_mpoly_ctx.get(("z","l","m")); z,l,m=C.gens()
    assert z**3/4+l/6-z*(z*z/3+C.constant(1)/6)==(l-z)/6-z**3/12
    assert z**3/5+m/6-z*(z*z/4+l/6)==(m-z*l)/6-z**3/20
    assert (z**3/3-z**3/2)/6==-z**3/36
    assert (z**4/4-z**4/3)/6==-z**4/72
print("Two literal low-power signed laws: fourth coefficients and independent cubic pair residuals verified.")

