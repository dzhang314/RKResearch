#!/usr/bin/env python3
from fractions import Fraction
from itertools import product
D = [-1,20,-120,300,-330,132]
L6 = [1,-42,420,-1680,3150,-2772,924]
assert [(k+1)*a for k,a in enumerate(L6[1:])] == [42*a for a in D]
iD = sum(Fraction(a,k+1) for k,a in enumerate(D))
iD2 = [sum(Fraction(D[i]*D[j],i+j+k+1)
           for i,j in product(range(6),repeat=2)) for k in range(2)]
assert iD == 0 and iD2 == [Fraction(1,21),Fraction(1,42)]
assert sum(D) == 1 and D[0] == -1
print("Exact endpoint moments: integral D=0, D^2=1/21, X D^2=1/42; D=L6'/42.")
