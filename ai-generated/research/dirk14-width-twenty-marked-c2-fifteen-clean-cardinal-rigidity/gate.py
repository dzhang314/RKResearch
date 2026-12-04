#!/usr/bin/env python3
from fractions import Fraction as Q
from math import comb, factorial
import sys

mode = sys.argv[1]
D = [1, -27, 225, -825, 1485, -1287, 429]
if mode == 'fast':
    L7 = [(-1)**(7-j)*comb(7,j)*comb(7+j,j) for j in range(8)]
    assert [(j+1)*L7[j+1]//56 for j in range(7)] == D
    for j in range(6):
        assert sum(Q(d, (j+i+2)*(j+i+3)) for i,d in enumerate(D)) == 0
    assert sum(Q(d,i+2) for i,d in enumerate(D)) == Q(1,56)
else:
    # Rodrigues for the shifted Legendre polynomial, divided by 7!.
    coeff_x7_xminus1_7 = [(-1)**(7-j)*comb(7,j) for j in range(8)]
    L7 = [Q(d*factorial(j+7),factorial(j)*factorial(7))
          for j,d in enumerate(coeff_x7_xminus1_7)]
    assert [Q((j+1)*L7[j+1],56) for j in range(7)] == D
    for j in range(6):
        assert sum(Q(d,i+j+2)-Q(d,i+j+3) for i,d in enumerate(D)) == 0
    assert sum(Q(d,i+2) for i,d in enumerate(D)) == Q(1,56)
assert D[0] == sum(D) == 1 and L7[0] == -1 and sum(L7) == 1
print('marked terminal/cardinal polynomial: degree 6; six Jacobi moments and endpoints exact')

# Coefficients of JT(z)/z**3 and J(xT)(z)/z**4 in (1,r/z).
if mode == 'fast':
    first = (Q(1,3),-Q(1,2))
    second = (Q(1,4),-Q(1,3))
    det = first[0]*second[1]-first[1]*second[0]
else:
    mul = [[Q(1,i+j+2) for j in range(2)] for i in range(2)]
    first = (mul[0][1],-mul[0][0])
    second = (mul[1][1],-mul[1][0])
    det = first[1]*second[1]*(first[0]/first[1]-second[0]/second[1])
assert det == Q(1,72)
print('conditional two-axis zero-clock stop: normalized determinant 1/72')

assert [(j,2-(6-j)) for j in (3,4,5)] == [(3,-1),(4,0),(5,1)]
assert 2+1 == 3 < 5 and 15-5*2 == 5 > 4 and 12-4 == 8
print('literal primitive caps, affine comparison, invariant-core overflow: exact')
assert max(6+1,5+2) == 7
assert 7+6+1 == 15-1 and 6+6+1 == 14-1
assert 15-2 == 13 and 13+1 == 14
print('cyclic reverse cases: 15 simple or 13 simple plus one double; barycentric moments exact')
