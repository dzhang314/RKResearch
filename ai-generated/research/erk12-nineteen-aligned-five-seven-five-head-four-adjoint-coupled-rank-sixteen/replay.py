"""Exact nonzero primitive at all five fixed honest interiors."""
from fractions import Fraction
from math import isqrt, prod

PRIME = 181
D = [-1, 20, -120, 300, -330, 132]
ROOTS = [52, 81, 91, 101, 130]


def eval_poly(coeffs, x):
    return sum(v * x ** j for j, v in enumerate(coeffs))


def main():
    assert all(PRIME % p for p in range(2, isqrt(PRIME) + 1))
    assert 132 % PRIME and 42 % PRIME and len(set(ROOTS + [0, 1])) == 7
    assert all(eval_poly(D, x) % PRIME == 0 for x in ROOTS)
    assert all(eval_poly([j * v for j, v in enumerate(D)][1:], x) % PRIME
               for x in ROOTS)
    primitive_42 = [0, 0, -21, 280, -1260, 2520, -2310, 792]
    assert primitive_42 == [0, 0] + [42 * Fraction(v, j + 2)
                                     for j, v in enumerate(D)]
    assert eval_poly(primitive_42, 1) == 1
    values = [eval_poly(primitive_42, x) % PRIME for x in ROOTS]
    assert values == [166, 103, 96, 10, 53] and prod(values) % PRIME == 148
    print("5 fixed nonzero JF values; product 148 mod 181")


if __name__ == "__main__":
    main()
