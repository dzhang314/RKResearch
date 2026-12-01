"""Exact omitted-interior chronology and actual honest-tap determinant."""
from fractions import Fraction
from itertools import permutations
from math import isqrt, prod

PRIME = 181
XI = [52, 81, 91, 101, 130]
D = [-1, 20, -120, 300, -330, 132]


def mul(a, b):
    c = [0] * (len(a) + len(b) - 1)
    for i, v in enumerate(a):
        for j, w in enumerate(b):
            c[i + j] += v * w
    return c


def integrate(a, x):
    return sum(Fraction(v, i + 1) * x ** (i + 1)
               for i, v in enumerate(a))


def main():
    assert all(PRIME % p for p in range(2, isqrt(PRIME) + 1))
    assert 132 % PRIME and 42 % PRIME and 60 % PRIME
    assert len(set(XI + [0, 1])) == 7
    assert all(sum(a * x ** j for j, a in enumerate(D)) % PRIME == 0
               for x in XI)
    gates = []
    for x, y in permutations(XI, 2):
        G = [1]
        for z in XI:
            if z != x:
                G = mul(G, [-z, 1])
        f, g = [0] + D, [0] + G
        det = 42 * 60 * (integrate(f, x) * integrate(g, y)
                         - integrate(f, y) * integrate(g, x))
        assert det.denominator == 1 and det.numerator % PRIME
        gates.append(det.numerator % PRIME)
    assert len(gates) == 20 and prod(gates) % PRIME == 45
    print("20 exact omitted-interior honest taps; product 45 mod 181")


if __name__ == "__main__":
    main()
