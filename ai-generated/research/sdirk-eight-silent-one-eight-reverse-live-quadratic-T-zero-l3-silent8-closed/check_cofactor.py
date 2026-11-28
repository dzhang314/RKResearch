"""Exact universal Cauchy recurrence checks; no scalar precision beyond seven."""
from base_model import *
L5=(Q(-1,252),Q(5,42),Q(-5,6),Q(20,9),Q(-5,2),Q(1))
def W(F):
    return sum((coeff(F,4,i)*s**(i-1-j)*Q(1,j+1)
                for i in range(1,F.degrees()[4]+1) for j in range(i)),zero)
def I(F):return sum((coeff(F,4,i)*Q(1,i+1) for i in range(F.degrees()[4]+1)),zero)
f4,f5=ev(L4,s),ev(L5,s)
A=(s-r)*(g+t*s)**2
assert all(not I(s**i*f4) for i in range(4))
assert all(not I(s**i*f5) for i in range(5))
assert W((s-r)*f4)==(s-r)*W(f4)
assert W(A*f5)==A*W(f5)
assert f4*W(f5)-f5*W(f4)==Q(1,44100)
print('Shared quintic transfer and divided cofactor identity: exact.')
