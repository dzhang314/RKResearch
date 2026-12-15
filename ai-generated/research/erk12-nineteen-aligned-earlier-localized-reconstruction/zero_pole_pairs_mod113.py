"""Mod-113 product for the zero-pole pair test. No external packages."""

from itertools import permutations

p = 113
D5 = [-1, 20, -120, 300, -330, 132]
L = [1, -42, 420, -1680, 3150, -2772, 924]


def at(a, t):
    return sum(c * pow(t, i, p) for i, c in enumerate(a)) % p


def times_linear(a, v):
    return [(b - v * c) % p for b, c in zip([0] + a, a + [0])]


roots = [t for t in range(p) if at(D5, t) == 0]
assert roots == [7, 21, 57, 93, 107]
product = 1
for x, y in permutations(roots, 2):
    integrand = [0, 1]
    for v in roots:
        if v != y:
            integrand = times_linear(integrand, v)
    E = [0] + [c * pow(i, -1, p) % p for i, c in enumerate(integrand, 1)]
    product *= at(L, x) * at(E, y) - at(L, y) * at(E, x)
    product %= p
assert product == 49
print(f"Zero-pole ordered-pair product: {product} mod {p}")
