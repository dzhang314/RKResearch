#!/usr/bin/env python3
"""Exact quintic fixed-grid one-right stop at three true contrast labels."""

from collections import Counter
from itertools import combinations

from flint import fmpq_poly, fq_default_ctx, fq_default_poly_ctx


def jacobi_grid(x):
    weight = x * (1 - x)
    p = weight**8
    for _ in range(7):
        p = p.derivative()
    q, remainder = divmod(p, weight)
    assert remainder.is_zero() and q.degree() == 7
    return q / q[7]


def main():
    prime = 103
    field = fq_default_ctx(prime, 4, "w")
    polynomials = fq_default_poly_ctx(field)
    x = polynomials.gen()
    zero, one = field(0), field(1)
    rx = fmpq_poly([0, 1])
    rational = jacobi_grid(rx)
    assert all((rx * (1 - rx) * rational * rx**j).integral()(1) == 0
               for j in range(7))
    assert all(int(a.denominator) % prime != 0 for a in rational)
    reduced = jacobi_grid(x)
    assert reduced == polynomials(
        [field(int(a.numerator) % prime) / field(int(a.denominator) % prime)
         for a in rational]
    )
    roots = [a for a, e in reduced.roots() if e == 1]
    assert len(roots) == 7 and len(set(roots)) == 7
    assert zero not in roots and one not in roots
    nodes = [one] + roots
    inverse = [zero] + [field(pow(j, -1, prime)) for j in range(1, 8)]
    count = Counter()

    for contrast in combinations(nodes, 3):
        q = x
        for y in nodes:
            if y not in contrast:
                q *= x - y
        assert q.degree() == 6
        for a in contrast:
            if a == one:
                continue
            value = sum((q[j] * a**(j + 1) * inverse[j + 1]
                         for j in range(7)), zero)
            assert value != zero, (contrast, a)
            count[one in contrast] += 1

    assert count == {False: 105, True: 42}
    print("prime 103 split degree 4; absent origin:", count[False])
    print("prime 103 split degree 4; present origin:", count[True])
    print("all quintic one-right primitives explicitly nonzero:", sum(count.values()))


if __name__ == "__main__":
    main()
