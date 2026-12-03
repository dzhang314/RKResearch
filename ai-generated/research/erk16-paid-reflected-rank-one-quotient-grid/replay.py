#!/usr/bin/env python3
"""Exact rational Jacobi grid, beta Gram and cardinal-weight units."""
from flint import fmpq as F, fmpq_mat as M, fmpq_poly as P

PAID = (2, 3, 5, 7, 11, 13)
x = P([0, 1])
D = (2*x-1)*P([1,-33,319,-1287,2431,-2145,715])/1430
H = x*(x-1)*D

def unit_int(n):
    n = abs(int(n))
    assert n
    for p in PAID:
        while n % p == 0:
            n //= p
    return n == 1

def unit(q):
    return unit_int(q.numer()) and unit_int(q.denom())

def integ(p):
    return sum((a / (k+1) for k,a in enumerate(p)), F(0))

beta = M([[F(1, (i+j+2)*(i+j+3)) for j in range(7)] for i in range(7)]).det()
assert unit(beta)
assert all(integ(x*(1-x)*D*x**j) == 0 for j in range(7))
assert sum((a*(1-x)**k for k,a in enumerate(D)), P()) == -D
assert D.degree() == 7 and D[7] == 1 and H[9] == 1
disc = H.resultant(H.derivative())
assert unit(disc)
W = P([sum((H[j]/(j-k) for j in range(k+1,10)), F(0)) for k in range(9)])
res = H.resultant(W)
assert res == F(1, 2**29 * 3**18 * 5**8 * 7**7 * 11**7 * 13**5)
print('beta Gram determinant:', beta)
print('beta moments zero: 7; reflection sign: odd')
print('nine-knot discriminant:', disc)
print('cardinal numerator resultant:', res)
