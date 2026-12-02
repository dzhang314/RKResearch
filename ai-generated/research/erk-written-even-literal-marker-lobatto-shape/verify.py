from fractions import Fraction as Q
from math import comb


def ell(poly, shift=0):
    return sum((c / (i + shift + 1) for i, c in enumerate(poly)), Q(0))


def det_positive_pivots(mat):
    mat = [row[:] for row in mat]
    nonzero = Q(1)
    for i in range(len(mat)):
        pivot = mat[i][i]
        assert pivot > 0
        nonzero *= pivot
        for j in range(i + 1, len(mat)):
            multiplier = mat[j][i] / pivot
            for k in range(i, len(mat)):
                mat[j][k] -= multiplier * mat[i][k]
    return nonzero


for q in range(2, 11):
    legendre = [Q((-1) ** (q - i) * comb(q, i) * comb(q + i, q))
                for i in range(q + 1)]
    derivative = [i * legendre[i] for i in range(1, q + 1)]
    terminal_weight = Q(1, q * (q + 1))
    model = [Q(0)] + [terminal_weight * c for c in derivative]
    dimension = q - 1
    gram = [[Q(1, i + j + 2) - Q(1, i + j + 3)
             for j in range(dimension)] for i in range(dimension)]
    det = det_positive_pivots(gram)
    assert sum(legendre) == 1 and sum(derivative) == q * (q + 1)
    assert all(ell(legendre, j) == 0 for j in range(q))
    assert all(ell(derivative, j + 1) == ell(derivative, j + 2)
               for j in range(q - 1))
    assert model[0] == 0 and sum(model) == 1 and model[q] != 0
    assert all(ell(model, j) == terminal_weight for j in range(q))
    if q == 6:
        assert model == [0, -1, 20, -120, 300, -330, 132]
    print(f'q={q} polynomial-degree={q} endpoint-weight={terminal_weight} '
          f'Gram-det={det} all {q} endpoint moments checked')
