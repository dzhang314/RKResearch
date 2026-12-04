#!/usr/bin/env python3
"""Exact paired-terminal invisible-q3 moment certificates."""
from itertools import combinations
from math import comb
from flint import fmpq_poly, fq_default_ctx, fq_default_poly_ctx

prime = 103
field = fq_default_ctx(prime, 4, "w")
polys = fq_default_poly_ctx(field)
X = polys.gen()
zero, one = field(0), field(1)

def primitive_grid(x):
    g = (x*(x-1))**8
    for _ in range(9):
        g = g.derivative()
    return g/g[7]

rational = primitive_grid(fmpq_poly([0,1]))
grid_poly = primitive_grid(X)
assert all(int(c.denominator) % prime for c in rational)
assert grid_poly == polys([field(int(c.numerator) % prime)/field(int(c.denominator) % prime)
                           for c in rational])
grid = [a for a, m in grid_poly.roots() if m == 1]
assert len(grid) == len(set(grid)) == 7 and zero not in grid and one not in grid

ordinary = {}
for at_zero in (0,1):
    count = 0
    for factors in combinations(grid,4-at_zero):
        R = X**at_zero
        for u in factors:
            R *= X-u
        for a in grid:
            if a in factors:
                continue
            m0,m1,m2 = [sum((R[i]*a**(i+j+2)/field(i+j+2) for i in range(5)),zero)
                        for j in range(3)]
            assert m0*m2-m1*m1 != zero, (at_zero, factors, a)
            count += 1
    ordinary[at_zero]=count
assert ordinary == {0:105, 1:140}

def determinant(rows):
    matrix = [row[:] for row in rows]
    value = one
    for j in range(len(matrix)):
        pivot = next((i for i in range(j,len(matrix)) if matrix[i][j] != zero),None)
        if pivot is None:
            return zero
        if pivot != j:
            matrix[pivot],matrix[j] = matrix[j],matrix[pivot]
            value=-value
        scale=matrix[j][j]
        value*=scale
        for i in range(j+1,len(matrix)):
            r=matrix[i][j]/scale
            for h in range(j,len(matrix)):
                matrix[i][h]-=r*matrix[j][h]
    return value

pairs=0
for a in grid:
    for z in [zero]+grid:
        mat=[[a**(j+m+1)/field(j+m+1) for m in range(5)] for j in (1,2,3)]
        mat.extend([[sum((field((-1)**i*comb(j,i))*(one-z**(m+i+1))/field(m+i+1)
                         for i in range(j+1)),zero) for m in range(5)] for j in (1,2)])
        assert determinant(mat)!=zero, (a,z)
        pairs+=1
assert pairs==56
print("Prime 103: both endpoint values nonzero and seven simple interior roots.")
print("Unknown linear times fixed quartic: 105 + 140 exact nonzero two-moment determinants.")
print("Fixed first/last, 3 forward + 2 reverse: 56/56 exact nonzero 5-by-5 determinants.")
