"""Exact fixed Lobatto cardinal determinants for the true honest timing."""
from fractions import Fraction
from itertools import permutations
from math import isqrt, prod

PRIME = 181
XI = (52, 81, 91, 101, 130)
D = (-1, 20, -120, 300, -330, 132)
F = (0, *D)
SCALE = 420


def value(coeffs, x):
    return sum(c * x**i for i, c in enumerate(coeffs))


def divided(coeffs, a):
    """Coefficients of (P(X)-P(a))/(X-a), whether or not P(a)=0."""
    q = [0] * (len(coeffs) - 1)
    q[-1] = coeffs[-1]
    for i in range(len(q) - 2, -1, -1):
        q[i] = coeffs[i + 1] + a * q[i + 1]
    return q


def primitive(coeffs, x):
    result = SCALE * sum(Fraction(c, i+1) * x**(i+1)
                         for i, c in enumerate(coeffs))
    assert result.denominator == 1
    return result.numerator


def gate(x, y, a):
    q = divided(F, a)
    return primitive(F, x) * primitive(q, y) - primitive(F, y) * primitive(q, x)


def main():
    assert all(PRIME % i for i in range(2, isqrt(PRIME) + 1))
    assert 132 % PRIME and SCALE % PRIME
    assert len(set([0, 1, *XI])) == 7 and len(XI) == len(D) - 1
    assert all(value(D, a) % PRIME == 0 for a in XI)
    assert all(primitive(F, a) % PRIME for a in XI)
    singles = [gate(x, y, a) % PRIME for x, y in permutations(XI, 2)
               for a in XI if a != x]
    doubles = [(gate(x, y, a) * gate(x, z, b) -
                gate(x, y, b) * gate(x, z, a)) % PRIME
               for x, y, z, a, b in permutations(XI)]
    assert len(singles) == 80 and all(singles) and prod(singles) % PRIME == 170
    assert len(doubles) == 120 and all(doubles) and prod(doubles) % PRIME == 42
    print("80 exact pair contacts and 120 exact two-row minors; products 170, 42 mod 181")


if __name__ == "__main__":
    main()
