#!/usr/bin/env python3
"""Exact finite Gram check for the five monomial receiver models."""
from fractions import Fraction as F


def determinant(matrix):
    matrix = [row[:] for row in matrix]
    det = F(1)
    for i in range(len(matrix)):
        k = next((k for k in range(i, len(matrix)) if matrix[k][i]), None)
        if k is None:
            return F(0)
        if k != i:
            matrix[i], matrix[k] = matrix[k], matrix[i]
            det = -det
        p = matrix[i][i]
        det *= p
        for k in range(i + 1, len(matrix)):
            q = matrix[k][i] / p
            for j in range(i + 1, len(matrix)):
                matrix[k][j] -= q * matrix[i][j]
            matrix[k][i] = F(0)
    return det


for k in range(1, 6):
    for m in range(1, 6):
        gram = [[F(1, k + 1 + i + j) for i in range(m)] for j in range(m)]
        tail = [[entry - F(1, 56) for entry in row] for row in gram]
        ratio = determinant(tail) / determinant(gram)
        assert ratio == 1 - F(m * (m + k), 56) > 0
    print(f'k={k}: degree-four leverage {5*(5+k)}; terminal ratio {ratio}')
print('25 exact positive leading-minor ratios checked')
