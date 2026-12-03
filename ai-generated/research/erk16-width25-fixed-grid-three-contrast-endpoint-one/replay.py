#!/usr/bin/env python3
"""The endpoint-1 supplement to the fixed-grid one-right quintic checks."""

from itertools import combinations

from flint import fmpq_poly, fq_default_ctx, fq_default_poly_ctx


def grid(x):
    weight = x * (1 - x)
    p = weight**8
    for _ in range(7):
        p = p.derivative()
    b, remainder = divmod(p, weight)
    assert remainder.is_zero() and b.degree() == 7
    return b / b[7]


def main():
    prime = 103
    field = fq_default_ctx(prime, 4, "w")
    polynomials = fq_default_poly_ctx(field)
    x = polynomials.gen()
    zero, one = field(0), field(1)
    rx = fmpq_poly([0, 1])
    rational = grid(rx)
    assert all(int(c.denominator) % prime != 0 for c in rational)
    reduced = grid(x)
    assert reduced == polynomials(
        [field(int(c.numerator) % prime) / field(int(c.denominator) % prime)
         for c in rational]
    )
    roots = [a for a, multiplicity in reduced.roots() if multiplicity == 1]
    assert len(roots) == 7 and len(set(roots)) == 7
    assert zero not in roots and one not in roots
    inverse = [field(pow(j, -1, prime)) for j in range(1, 8)]
    count = 0
    for internal in combinations(roots, 2):
        q = x
        for y in roots:
            if y not in internal:
                q *= x - y
        assert q.degree() == 6
        moment = sum((q[j] * inverse[j] for j in range(7)), zero)
        assert moment != zero, internal
        count += 1
    assert count == 21
    print("prime 103 split degree 4; explicitly nonzero endpoint-1 stops:", count)


if __name__ == "__main__":
    main()
