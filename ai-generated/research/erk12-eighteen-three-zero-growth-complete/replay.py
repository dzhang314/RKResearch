"""Exact split-prime obstruction for the two genuine ERK12 model completions."""
from itertools import permutations
from math import isqrt, prod

PRIME = 181
assert all(PRIME % d for d in range(2, isqrt(PRIME) + 1))


def D(x):
    return (((((132 * x - 330) * x + 300) * x - 120) * x + 20)
            * x - 1) % PRIME


def multiply_linear(p, a):
    return [
        ((p[i - 1] if i else 0) - a * (p[i] if i < len(p) else 0)) % PRIME
        for i in range(len(p) + 1)
    ]


roots = [x for x in range(PRIME) if D(x) == 0]
assert roots == [52, 81, 91, 101, 130]
assert all(x not in [0, 1] for x in roots)
assert 132 % PRIME and all(d % PRIME for d in range(2, 7))
derivative = {
    x: (132 * prod(x - y for y in roots if x != y)) % PRIME
    for x in roots
}
assert all(derivative.values())


def inverse(x):
    return pow(x % PRIME, -1, PRIME)


def J(row, label):
    others = [x for x in roots if x != label]
    anchored_cardinal = [0, 1]
    for x in others:
        anchored_cardinal = multiply_linear(anchored_cardinal, x)
    denominator = label * prod(label - x for x in others)
    return inverse(denominator) * sum(
        coef * pow(row, j + 1, PRIME) * inverse(j + 1)
        for j, coef in enumerate(anchored_cardinal)
    ) % PRIME


matrix = {(a, b): J(a, b) for a in roots for b in roots}
assert all(matrix.values())
assert prod(matrix.values()) % PRIME == 149
certificates = []
for gamma, delta in permutations(roots, 2):
    moments = [
        sum(
            matrix[delta, x] * inverse(derivative[x] * matrix[gamma, x])
            * (x - gamma) * pow(x, k, PRIME)
            for x in roots
        ) % PRIME
        for k in range(3)
    ]
    s0, s1, s2 = moments
    certificates.append((s0 * s2 - s1 * s1) % PRIME)
assert certificates == [
    158, 6, 121, 99, 152, 45, 87, 90, 116, 73,
    59, 15, 42, 52, 70, 162, 29, 25, 135, 90,
]
assert all(certificates) and prod(certificates) % PRIME == 8
print("degree-preserving D split 181: 5 roots, 25 invertible integral entries")
print("20 ordered two-completion determinants nonzero, product 8 mod 181")
