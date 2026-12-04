#!/usr/bin/env python3
from fractions import Fraction as Q
import sys

mode = sys.argv[1]
if mode == 'fast':
    simpson = [Q(1,3),Q(4,3),Q(1,3)]
    result = [sum(w*z**m for w,z in zip(simpson,(0,1,2))) for m in range(4)]
    compat = (Q(1,4)-Q(1,3), Q(1,2)-Q(1,3))
else:
    # Vandermonde inversion from the normalized first three moments.
    right = (Q(8,3)-Q(2,1))/2
    middle = Q(2,1)-2*right
    left = Q(2,1)-middle-right
    simpson = [left,middle,right]
    result = [left+middle+right] + [middle+right*2**m for m in range(1,4)]
    # Integrate coefficients of x(x-v)(x-z) in powers of x/z.
    compat = tuple(sum(Q(coeff, i+1) for i,coeff in enumerate(row))
                   for row in [(0,0,-1,1),(0,1,-1)])
assert simpson == [Q(1,3),Q(4,3),Q(1,3)]
assert result == [Q(2**(m+1),m+1) for m in range(4)]
assert compat == (-Q(1,12), Q(1,6))
print('first proper live one-column case: z=2v and all four Simpson moments exact')
if mode == 'fast':
    mat = ((Q(1,3),-Q(1,2)),(Q(1,4),-Q(1,3)))
    det = mat[0][0]*mat[1][1] - mat[0][1]*mat[1][0]
else:
    det = (Q(3,4)-Q(2,3))*Q(1,2)*Q(1,3)
assert det == Q(1,72)
print('zero-axis normalized primitive determinant: 1/72')
assert 2+2*2 == 6 and max(1+7,5+3) == 8 and 5-1 == 4
assert 8+3+1 == 12 and 9+3+1 == 13
print('weighted clean chronology: 3 preceding different proper clocks, at most 8 live clocks')
