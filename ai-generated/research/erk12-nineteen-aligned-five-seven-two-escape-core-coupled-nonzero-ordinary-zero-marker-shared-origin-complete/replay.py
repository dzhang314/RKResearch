#!/usr/bin/env python3
from fractions import Fraction
from flint import fmpz_mod_poly_ctx
p=1697
C=fmpz_mod_poly_ctx(p)
X=C.gen()
D5=C([-1,20,-120,300,-330,132])
F=X*D5
J=C([0]+[int(a/(i+1))for i,a in enumerate(F.coeffs())])
roots=sorted((int(a),m)for a,m in D5.roots())
assert roots==[(216,1),(337,1),(849,1),(1361,1),(1482,1)]
assert [int(J(a))for a,m in roots]==[212,1395,774,145,1266]
assert sum((Fraction(v,i+2)for i,v in enumerate([-1,20,-120,300,-330,132])),Fraction(0))==Fraction(1,42)
print('Primitive of the fixed terminal polynomial: nonzero at all five interior labels and 1/42 at the terminal.')
