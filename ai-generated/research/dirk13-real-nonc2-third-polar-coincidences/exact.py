from fractions import Fraction as F
# Negative definite normalized integral before multiplication by u³:
# ∫s(1−s)(us−w)² ds=u²/20−u w/6+w²/6.
A,B,C=F(1,20),-F(1,12),F(1,6)
assert A*C-B*B==F(1,720)>0 and A>0
print('The normalized real quadratic ∫s(1−s)(us−w)² has positive leading minor 1/20 and determinant 1/720.')
