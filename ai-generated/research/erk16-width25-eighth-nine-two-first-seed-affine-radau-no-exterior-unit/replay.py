"""Exact finite Radau pencil check at 103 and the characteristic-zero place 107."""

from math import comb
from flint import fmpz_mod_poly_ctx, fq_default_ctx, fq_default_poly_ctx


def jacobi(n):
    # d^n[Y^n(Y-1)^(n+1)]/n! in ascending exponents.
    p = [(-1)**(n+1-k) * comb(n+1, k) * comb(n+k, n) for k in range(n+2)]
    q = [0] * (n+1)
    for i in range(n+1, 0, -1):
        q[i-1] = p[i]
        p[i-1] += p[i]
    assert p[0] == 0
    return q


J7 = jacobi(7)
J8 = jacobi(8)
assert J7 == [-1, 63, -945, 5775, -17325, 27027, -21021, 6435]
assert J8 == [1, -80, 1540, -12320, 50050, -112112, 140140, -91520, 24310]
DX = [6, -15, 10]
L3 = [-1, 12, -30, 20, 0]
L4 = [1, -20, 90, -140, 70]


def all_roots(poly):
    roots = poly.roots()
    assert len(roots) == poly.degree()
    assert all(m == 1 and poly(r) == 0 for r, m in roots)
    return [r for r, _ in roots]


def solve(prime, base_degree):
    if base_degree == 2:
        mod = fmpz_mod_poly_ctx(prime)(
            [6 * pow(10, -1, prime) % prime, -15 * pow(10, -1, prime) % prime, 1]
        )
        base = fq_default_ctx(modulus=mod, var="x")
    else:
        base = fq_default_ctx(prime, 1, var="x")
    R = fq_default_poly_ctx(base)
    V = R.gen()
    total = 0
    for x in all_roots(R(DX)):
        assert x != 0 and x != 1 and 70 * (30*x - 28) != 0
        numer = R([c*x**i for i, c in enumerate(J8)]) * R(J7)
        numer -= R([c*x**i for i, c in enumerate(J7)]) * R(J8)
        A, rem = divmod(numer, V)
        assert rem.is_zero() and A.degree() == 14
        assert A(0) != 0
        assert A.leading_coefficient() == 24310*6435*x**7*(x-1)
        _, factors = A.factor()
        for fac, multiplicity in factors:
            assert multiplicity == 1
            d = fac.degree()
            extension = fq_default_ctx(prime, base_degree * d, var="w")
            S = fq_default_poly_ctx(extension)
            if base_degree == 2:
                alpha = all_roots(S(DX))[0]
            else:
                alpha = extension(0)

            def embed(a):
                return sum(extension(c) * alpha**i for i, c in enumerate(a.to_list()))

            xx = embed(x)
            assert S(DX)(xx) == 0
            factor_lift = S([embed(c) for c in fac.coeffs()])
            for v in all_roots(factor_lift):
                assert v != 0
                q = S([
                    ((5*xx+6)*a + (30*xx-28)*b)*v**(4-i)
                    for i, (a, b) in enumerate(zip(L3, L4))
                ])
                assert q.degree() == 4
                p = S(J7)(v)*S(J8) - S(J8)(v)*S(J7)
                assert q.gcd(p).degree() == 0
                total += 1
    assert total == 28
    print(f"{prime}: {total} actual quadratic-parameter and Radau-root gcd checks")


if __name__ == "__main__":
    solve(103, 2)
    solve(107, 1)
