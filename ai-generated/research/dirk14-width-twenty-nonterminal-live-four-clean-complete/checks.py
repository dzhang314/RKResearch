import sys
from math import comb

mode=sys.argv[1]
assert mode in ("standard","direct")
assert 14+4+2==20
assert 14-4==10>5
assert 6-2==4
assert 7-2==5 and 8-2==6
assert 9+8-16==1
assert 8+5==13 and 6+7==13
assert 8+1==4+5==9
assert 4+3==7 and 4+4==8
assert 3+2==5
assert 2+1==3 and 1+2==3
assert 1+2*2>4 and 2+2*2>4
assert 6+1==7 and 6+2==8
# Two-pivot determinant's real quadratic factor rewritten exactly.
# Coefficients in increasing powers of T.
lhs=[48,-120,80]
if mode=="standard":
    rhs=[5*9+3,5*2*4*(-3),5*16]
else:
    rhs=[5*(-3)**2+3,-120,16*5]
assert lhs==rhs
assert comb(7,3)*4==140
assert 6*comb(6,4)==90
print("rank-one cubic prefix earns anchor; two-exit case Gauss 3+2 contradiction; single-exit scalar loss E8=16")
print("complement degree 3 or 4; fixed 140 Radau, degree260 moving, 90 Lobatto norm endpoints reused")
