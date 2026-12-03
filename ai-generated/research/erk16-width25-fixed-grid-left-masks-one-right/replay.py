#!/usr/bin/env python3
"""Exact fixed-grid primitive determinants with only one right read."""

from collections import Counter
from itertools import combinations, permutations

from flint import fmpq_poly, fq_default_ctx, fq_default_poly_ctx


def grid(x):
    weight = x * (1 - x)
    q = weight**8
    for _ in range(7):
        q = q.derivative()
    q, remainder = divmod(q, weight)
    assert remainder.is_zero() and q.degree() == 7
    return q / q[7]


def full_rank(matrix, zero):
    """Eliminate on the successive trailing blocks."""
    a = [row[:] for row in matrix]
    n = len(a)
    assert all(len(row) == n for row in a)
    for j in range(n):
        pivot = next((i for i in range(j, n) if a[i][j] != zero), None)
        if pivot is None:
            return False
        a[j], a[pivot] = a[pivot], a[j]
        for i in range(j + 1, n):
            if a[i][j] != zero:
                multiple = a[i][j] / a[j][j]
                for k in range(j + 1, n):
                    a[i][k] -= multiple * a[j][k]
    return True


def main():
    p = 103
    field = fq_default_ctx(p, 4, "w")
    polynomials = fq_default_poly_ctx(field)
    x = polynomials.gen()
    zero, one = field(0), field(1)
    rx = fmpq_poly([0, 1])
    rational_grid = grid(rx)
    assert all((rx * (1 - rx) * rational_grid * rx**k).integral()(1) == 0
               for k in range(7))
    reduced_grid = grid(x)
    assert all(int(c.denominator) % p != 0 for c in rational_grid)
    assert reduced_grid == polynomials(
        [field(int(c.numerator) % p) / field(int(c.denominator) % p)
         for c in rational_grid]
    )
    roots = [a for a, multiplicity in reduced_grid.roots() if multiplicity == 1]
    assert len(roots) == 7 and len(set(roots)) == 7
    assert zero not in roots and one not in roots
    nodes = [one] + roots
    inverse = [zero] + [field(pow(k, -1, p)) for k in range(1, 17)]

    def right(q, a):
        return sum((q[j] * a**(j + 1) * inverse[j + 1]
                    for j in range(q.degree() + 1)), zero)

    def left(q, a):
        return right(q, one) - right(q, a)

    checked = Counter()
    for degree, upper in ((3, 8), (4, 7)):
        for v in range(8 - degree, upper + 1):
            k = degree - (8 - v) + 1
            for contrast in combinations(nodes, v):
                includes_origin = one in contrast
                hull = polynomials(1)
                for a in nodes:
                    if a not in contrast:
                        hull *= x - a
                basis = [hull * x**j for j in range(k)]
                internal = [a for a in contrast if a != one]
                for a in internal:
                    other = [u for u in internal if u != a]
                    if k == 1:
                        starts = ((),)
                    else:
                        starts = permutations(other, 2 if includes_origin and k == 4 else 1)
                    for start in starts:
                        matrix = [[right(x * q, a) for q in basis]]
                        if k > 1:
                            u = start[0]
                            weight = x - 1 if includes_origin else polynomials(1)
                            first_tests = 2 if includes_origin and k == 4 else k - 1
                            for j in range(first_tests):
                                matrix.append([left(weight * x**j * q, u) for q in basis])
                            if includes_origin and k == 4:
                                matrix.append([left(weight * (x - u) * q, start[1])
                                               for q in basis])
                        assert len(matrix) == k and full_rank(matrix, zero), (
                            degree, v, includes_origin, contrast, a, start
                        )
                        checked[(degree, v, includes_origin)] += 1

    expected = {
        (3, 5, False): 105, (3, 5, True): 140,
        (3, 6, False): 210, (3, 6, True): 420,
        (3, 7, False): 42, (3, 7, True): 210,
        (3, 8, True): 210,
        (4, 4, False): 140, (4, 4, True): 105,
        (4, 5, False): 420, (4, 5, True): 420,
        (4, 6, False): 210, (4, 6, True): 420,
        (4, 7, False): 42, (4, 7, True): 840,
    }
    assert checked == expected and sum(checked.values()) == 3934
    print("degree, contrast count, origin flag, full-rank cases")
    for (degree, v, origin), count in sorted(checked.items()):
        print(degree, v, int(origin), count)
    print("prime 103 split degree 4; exact nonzero determinants:", sum(checked.values()))


if __name__ == "__main__":
    main()
