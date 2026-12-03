#!/usr/bin/env python3
"""Exact one-read Legendre and Jacobi divisor gates at the good prime 103."""
from itertools import combinations

from flint import fmpq_poly, fq_default_ctx, fq_default_poly_ctx, nmod_poly


P = 103


def roots_in(poly, extension):
    coeff = [int(a.numerator) * pow(int(a.denominator), -1, P) % P for a in poly]
    reduced = nmod_poly(coeff, P)
    assert reduced.degree() == poly.degree()
    assert reduced.gcd(reduced.derivative()).is_one()
    assert reduced(0) != 0 and reduced(1) != 0
    field = fq_default_ctx(P, extension, "w")
    algebra = fq_default_poly_ctx(field)
    fixed = algebra(coeff)
    roots = [a for a, e in fixed.roots() if e == 1]
    assert len(roots) == len(set(roots)) == fixed.degree()
    assert all(a != field(0) and a != field(1) for a in roots)
    return field, algebra, fixed, roots


def probe(field, algebra, fixed, roots, removed, weight, endpoint=False):
    x, zero, one = algebra.gen(), field(0), field(1)
    count = 0

    def check(subset, a):
        hull = algebra(1)
        for root in subset:
            hull *= x - root
        q, residual = divmod(fixed, hull)
        assert residual.is_zero()
        integrand = weight(x) * q
        primitive = algebra([zero] + [
            coeff * field(pow(j + 1, -1, P)) for j, coeff in enumerate(integrand)
        ])
        assert primitive(a) != zero

    if endpoint:
        for subset in combinations(roots, removed):
            check(subset, one)
            count += 1
    else:
        for a in roots:
            other = [b for b in roots if b != a]
            for subset in combinations(other, removed - 1):
                check((a,) + subset, a)
                count += 1
    return count


def main():
    x = fmpq_poly([0, 1])
    beta = x * (1 - x)
    legendre = beta**8
    for _ in range(8):
        legendre = legendre.derivative()
    legendre /= legendre[8]
    assert all((legendre * x**j).integral()(1) == 0 for j in range(8))

    numerator = beta**8
    for _ in range(7):
        numerator = numerator.derivative()
    jacobi, residual = divmod(numerator, beta)
    assert residual.is_zero()
    jacobi /= jacobi[7]
    assert all((beta * jacobi * x**j).integral()(1) == 0 for j in range(7))

    legendre_field = roots_in(legendre, 6)
    jacobi_field = roots_in(jacobi, 4)
    counts = [
        probe(*legendre_field, 3, lambda z: 1 + 0 * z),
        probe(*jacobi_field, 2, lambda z: z),
        probe(*jacobi_field, 3, lambda z: z),
        probe(*jacobi_field, 3, lambda z: z, endpoint=True),
        probe(*jacobi_field, 4, lambda z: z * (1 - z)),
    ]
    assert counts == [168, 42, 105, 35, 140]
    print("L8/remove3; J7/remove2; J7/remove3; J7/remove3/endpoint; J7/remove4")
    print("all nonzero: " + ", ".join(map(str, counts)))


if __name__ == "__main__":
    main()
