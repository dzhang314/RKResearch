"""Exact A-only storage control for an eight-stage presentation of classical RK4."""
from fractions import Fraction
from itertools import product


def rne(n, q):
    """Binary round-to-nearest, ties-to-even, on integer half-units."""
    if n < 0:
        return -rne(-n, q)
    shift = max(0, n.bit_length() - q)
    step = 1 << shift
    z, r = divmod(n, step)
    return (z + (2*r > step or (2*r == step and z % 2))) * step


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def mul(B, c):
    return tuple(dot(row, c) for row in B)


def had(a, b):
    return tuple(x*y for x, y in zip(a, b))


def tableau(q, k, sign):
    U = 1 << k
    m2 = ((1 << q) + 1)*U
    triplet = [sign*(m2+1), sign*(1-m2), -2*sign]
    B = [[0]*8 for _ in range(8)]
    for j in range(1, 4):
        B[j][0] = 1
    for j in range(4, 7):
        B[j][1] = 1
    B[7] = [0, *(-v for v in triplet), *triplet, 0]
    B[7][6] += 2
    return B


blocks = [(0,), (1, 2, 3), (4, 5, 6), (7,)]
w = (1, 2, 0, 0, 2, 0, 0, 1)
one = (1,)*8
cases = 0
for q, k, sign in product((11, 24, 53, 113), (1, 8, 30), (-1, 1)):
    exact = tableau(q, k, sign)
    stored = [[rne(x, q) for x in row] for row in exact]
    U = 1 << k
    for B, shift in ((exact, 0), (stored, sign*(U-1))):
        # Copies have identical rows, so summing taps within them is exact algebra.
        quotient = [tuple(sum(B[group[0]][j] for j in target)
                          for target in blocks) for group in blocks]
        assert quotient == [(0, 0, 0, 0), (1, 0, 0, 0), (0, 1, 0, 0),
                            (0, -2*shift, 2+2*shift, 0)]
        assert tuple(sum(w[j] for j in group) for group in blocks) == (1, 2, 2, 1)
        c = mul(B, one)
        assert c == (0, 1, 1, 1, 1, 1, 1, 2)
        c2, Bc = had(c, c), mul(B, c)
        assert tuple(dot(w, v) for v in (one, c, c2, Bc, had(c2, c),
                     mul(B, c2), had(c, Bc), mul(B, Bc))) == (
                         6, 6, 8, 4, 12, 4, 6, 2+2*shift)
        x, chain = one, []
        for _ in range(8):
            chain.append(dot(w, x))
            x = mul(B, x)
        assert chain == [6, 6, 4, 2+2*shift, 0, 0, 0, 0]
    cases += 1

delta = Fraction((1 << 30)-1, 24*(1 << 28))
print(f"{cases} exact cases; binary64 one-step difference = ±{delta} ({float(delta):.12g})")
