"""All exact fixed donor minors, including the third receiver's clock."""
from fractions import Fraction
from itertools import permutations
from math import isqrt, prod

PRIME = 479
XI = (64, 163, 240, 317, 416)
D = (-1, 20, -120, 300, -330, 132)
F = (0, *D)


def value(coeffs, x):
    return sum(c * x**i for i, c in enumerate(coeffs))


def divided(a):
    q = [0] * 6
    q[-1] = F[-1]
    for i in range(len(q) - 2, -1, -1):
        q[i] = F[i + 1] + a * q[i + 1]
    return q


def primitive(coeffs, x):
    v = 420 * sum(Fraction(c, i+1) * x**(i+1)
                  for i, c in enumerate(coeffs))
    assert v.denominator == 1
    return v.numerator


def numerator(x, y, a):
    q = divided(a)
    return primitive(F, x) * primitive(q, y) - primitive(F, y) * primitive(q, x)


def main():
    assert all(PRIME % j for j in range(2, isqrt(PRIME) + 1))
    assert 132 % PRIME and 420 % PRIME
    assert len(set([0, 1, *XI])) == 7 and len(XI) == len(D)-1
    assert all(value(D, a) % PRIME == 0 and primitive(F, a) % PRIME for a in XI)
    terms = [(numerator(x, y, z) * numerator(x, z, b) -
              numerator(x, y, b) * numerator(x, z, z)) % PRIME
             for x, y, z, b in permutations(XI, 4)]
    assert len(terms) == 120 and all(terms) and prod(terms) % PRIME == 147
    print("120 exact fixed diagonal-donor minors; product 147 mod 479")


if __name__ == "__main__":
    main()
