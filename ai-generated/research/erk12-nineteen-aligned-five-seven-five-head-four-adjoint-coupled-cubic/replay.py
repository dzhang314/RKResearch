"""Fixed reflected degree-two and degree-three divisors, exact replay."""
from fractions import Fraction
from itertools import combinations
from math import isqrt, prod

PRIME = 181
XI = [52, 81, 91, 101, 130]
F_SITES = [0] + XI
D = [-1, 20, -120, 300, -330, 132]


def mul(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, u in enumerate(a):
        for j, v in enumerate(b):
            out[i + j] += u * v
    return out


def gate(roots, a):
    coefficients = [1]
    for z in roots:
        coefficients = mul(coefficients, [1 - z, -1])
    y = 1 - a
    rational = sum(Fraction(v, j + 2) * y ** (j + 2)
                   for j, v in enumerate(coefficients))
    cleared = sum(v * (60 // (j + 2)) * y ** (j + 2)
                  for j, v in enumerate(coefficients))
    assert 60 * rational == cleared
    return cleared % PRIME


def main():
    assert all(PRIME % p for p in range(2, isqrt(PRIME) + 1))
    assert len(set(XI + [0, 1])) == 7 and 132 % PRIME and 60 % PRIME
    assert all(sum(v * a ** j for j, v in enumerate(D)) % PRIME == 0
               for a in XI)
    assert all(sum(j * v * a ** (j - 1) for j, v in enumerate(D) if j)
               % PRIME != 0 for a in XI)
    for k, expected in [(2, 130), (3, 12)]:
        values = [gate(roots, a)
                  for roots in combinations(F_SITES, k)
                  for a in F_SITES if a not in roots]
        assert len(values) == 60 and all(values)
        assert prod(values) % PRIME == expected
        print(f"60 reflected degree-{k} orientations; product {expected} mod {PRIME}")


if __name__ == "__main__":
    main()
