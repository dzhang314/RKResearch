"""Independent split-prime checks for the two fixed seven/ six-site gates."""

from itertools import combinations
from math import isqrt, prod


D = (-1, 20, -120, 300, -330, 132)


def roots_of_d(p, expected):
    assert p > 7 and all(p % i for i in range(2, isqrt(p) + 1))
    assert D[-1] % p and all((j * pow(j, -1, p)) % p == 1 for j in range(1, 7))
    roots = tuple(x for x in range(p)
                  if sum(a * pow(x, i, p) for i, a in enumerate(D)) % p == 0)
    assert roots == expected and 0 not in roots and 1 not in roots
    return roots


def marked_primitive(x, marks, p):
    poly = [0, 1]
    for a in marks:
        next_poly = [0] * (len(poly) + 1)
        for j, coeff in enumerate(poly):
            next_poly[j] -= a * coeff
            next_poly[j + 1] += coeff
        poly = next_poly
    return sum(coeff * pow(x, j + 1, p) * pow(j + 1, -1, p)
               for j, coeff in enumerate(poly)) % p


p = 181
d_roots = roots_of_d(p, (52, 81, 91, 101, 130))
ys = (1, *(1 - x for x in d_roots))
ys = tuple(y % p for y in ys)
reverse = [marked_primitive(y, marks, p)
           for y in ys
           for size in range(4)
           for marks in combinations(tuple(a for a in ys if a != y), size)]
assert len(reverse) == 156 and all(reverse) and prod(reverse) % p == 169
print("Split 181: 156 reflected Radau primitives nonzero; product 169.")

p = 43
d_roots = roots_of_d(p, (2, 9, 22, 35, 42))
forward = [marked_primitive(x, marks, p)
           for marks in combinations((0, *d_roots), 4)
           for x in (*d_roots, 1) if x not in marks]
assert len(forward) == 40 and all(forward) and prod(forward) % p == 3
print("Split 43: 40 original Lobatto primitives nonzero; product 3.")
