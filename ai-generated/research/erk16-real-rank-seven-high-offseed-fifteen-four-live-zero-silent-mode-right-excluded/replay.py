"""Exact fixed Lobatto right primitives in the four-live quintic case."""

from itertools import permutations
from math import comb, isqrt


def multiply(a, b, prime):
    out = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        for j, bj in enumerate(b):
            out[i + j] = (out[i + j] + ai * bj) % prime
    return out


def evaluate(poly, x, prime):
    out = 0
    for coeff in reversed(poly):
        out = (x * out + coeff) % prime
    return out


def integral(poly, start, stop, prime):
    return sum(
        coeff * (pow(stop, i + 1, prime) - pow(start, i + 1, prime))
        * pow(i + 1, -1, prime)
        for i, coeff in enumerate(poly)
    ) % prime


def main():
    legendre = [(-1)**(8 - j) * comb(8, j) * comb(8 + j, j) for j in range(9)]
    for prime, expected in ((1033, 972), (100483, 53876)):
        assert all(prime % d for d in range(2, isqrt(prime) + 1))
        derivative = [(j + 1) * legendre[j + 1] % prime for j in range(8)]
        assert derivative[-1] and evaluate(derivative, 0, prime)
        assert evaluate(derivative, 1, prime)
        roots = [x for x in range(2, prime) if evaluate(derivative, x, prime) == 0]
        assert len(roots) == 7
        product = 1
        tested = 0
        for a, xi in permutations(roots, 2):
            J = [1]
            for theta in roots:
                if theta not in (a, xi):
                    J = multiply(J, [-theta, 1], prime)
            G = multiply(multiply(J, [1, -1], prime), [-xi, 1], prime)
            value = integral(G, a, 1, prime)
            assert value, (a, xi)
            product = product * value % prime
            tested += 1
        assert (tested, product) == (42, expected)
        print(f"prime {prime}: roots {' '.join(map(str, roots))}")
        print(f"prime {prime}: {tested} integrals, product {product}")


if __name__ == "__main__":
    main()
