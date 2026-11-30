#!/usr/bin/env python3
"""Fixed no-half-knot and exact independent rational terminal tap checks."""
from fractions import Fraction
from itertools import permutations
from math import isqrt, prod
D=(1,-27,225,-825,1485,-1287,429)
for p,roots,expected in [
    (1237,(184,435,507,731,803,1054),1053),
    (202751,(8122,39185,86172,116580,163567,194630),142408),
]:
    assert len(set(roots))==6 and all(p % i for i in range(2,isqrt(p)+1))
    assert all(a and sum(x*a**j for j,x in enumerate(D))%p==0 for a in roots)
    vals=[(2*b-a)%p for a,b in permutations(roots,2)]
    assert len(vals)==30 and all(vals) and prod(vals)%p==expected
    print(f"p={p}: 30 no-half-knot guards, nonzero product {expected}")
checks=0
for a,u in permutations(map(Fraction,["-2/3","-1/5","1/4","3/7","3/5","7/6"]),2):
    b17,b18=Fraction(3,11),Fraction(-3,13)
    d=a*(2*a-3*u)/(6*(a-u))
    tap=b17*a**3/(6*b18*u*(a-u))
    assert b17*d*a+b18*tap*u==b17*a*a/2
    assert b17*d*a*a+b18*tap*u*u==b17*a**3/3
    assert tap
    checks+=1
print(f"PASS: {checks} signed exact terminal tap checks through degree two")
