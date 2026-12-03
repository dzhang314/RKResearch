"""Fixed-grid checks for the Gaussian (degree 8) and Lobatto (degree 7) alternatives."""

from itertools import permutations
from math import comb
from flint import fq_default_ctx, fq_default_poly_ctx

L8 = [1, -72, 1260, -9240, 34650, -72072, 84084, -51480, 12870]
D = [k * a for k, a in enumerate(L8) if k]


def roots(field, coeff, count):
    poly = fq_default_poly_ctx(field)(coeff)
    assert poly.degree() == count
    rr = poly.roots()
    assert len(rr) == count and all(m == 1 for _, m in rr)
    rr = [r for r, _ in rr]
    assert all(r != 0 and r != 1 and poly(r) == 0 for r in rr)
    return rr


def det(rows, field):
    M = [r[:] for r in rows]
    n = len(M)
    ans = field(1)
    for j in range(n):
        k = next((i for i in range(j, n) if M[i][j] != 0), None)
        if k is None:
            return field(0)
        if k != j:
            M[j], M[k] = M[k], M[j]
            ans = -ans
        d = M[j][j]
        ans *= d
        for i in range(j + 1, n):
            c = M[i][j] / d
            for k in range(j + 1, n):
                M[i][k] -= c * M[j][k]
            M[i][j] = field(0)
    return ans


def gaussian(p, extension):
    f = fq_default_ctx(p, extension, var="w")
    R = roots(f, L8, 8)
    checked = 0
    for r, v in permutations(R, 2):
        assert 10*r*r - 15*r*v + 6*v*v != 0
        checked += 1
    assert checked == 56
    print(f"Gaussian {p}^{extension}: {checked} pair checks")


def lobatto(p, extension):
    f = fq_default_ctx(p, extension, var="w")
    R = roots(f, D, 7)
    L = [[[u**(i+j+1) / f(i+j+1) for i in range(5)] for j in (1, 2)] for u in R]
    T = [
        [
            [
                sum(
                    f((-1)**k * comb(i, k)) * (1-z)**(j+k+1) / f(j+k+1)
                    for k in range(i+1)
                )
                for i in range(5)
            ]
            for j in (1, 2)
        ]
        for z in R
    ]
    checked = 0
    for u, z, a in permutations(range(7), 3):
        assert det(L[u] + T[z] + [[R[a]**k for k in range(5)]], f) != 0
        checked += 1
    assert checked == 210
    print(f"Lobatto {p}^{extension}: {checked} triple checks")


if __name__ == "__main__":
    gaussian(103, 6)
    gaussian(1033, 4)
    lobatto(103, 4)
    lobatto(1033, 1)
