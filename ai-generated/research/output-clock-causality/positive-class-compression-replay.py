#!/usr/bin/env python3
"""Two exact order-five examples of causal positive-class compression."""
from fractions import Fraction as F
from math import prod

if not __debug__:
    raise RuntimeError("Run without -O")


def dot(x, y):
    return sum((a * b for a, b in zip(x, y) if a and b), F(0))


def mv(A, x):
    return [dot(row, x) for row in A]


def had(x, y):
    return [a * b for a, b in zip(x, y)]


def order5(A, b):
    """Check the literal 17 ordinary conditions: 1,1,2,4,9 by tree size."""
    one = [1] * len(b)
    c = mv(A, one)
    c2, c3, c4 = ([x**k for x in c] for k in (2, 3, 4))
    d, e = mv(A, c), mv(A, c2)
    f = mv(A, d)
    cd = had(c, d)
    tests = [(one, 1), (c, 2), (c2, 3), (d, 6),
             (c3, 4), (cd, 8), (e, 12), (f, 24),
             (c4, 5), (had(c2, d), 10), (had(d, d), 20),
             (had(c, e), 15), (had(c, f), 30),
             (mv(A, c3), 20), (mv(A, cd), 40),
             (mv(A, e), 60), (mv(A, f), 120)]
    for v, den in tests:
        assert den * dot(b, v) == 1
    assert 720 * dot(b, mv(A, mv(A, f))) != 1  # next tall tree
    return len(tests)


def euler(free, fixed=()):
    fixed = tuple((m, F(w)) for m, w in fixed)
    sites = [F(1, m) for m in free]
    def cardinal(i, t):
        return prod((t - z) / (sites[i] - z)
                    for j, z in enumerate(sites) if i != j)
    weights = [cardinal(i, 0) - sum(w * cardinal(i, F(1, m)) for m, w in fixed)
               for i in range(len(free))]
    chains = list(fixed[:2]) + list(zip(free, weights)) + list(fixed[2:])
    for k in range(5):
        assert sum(w * F(1, m)**k for m, w in chains) == (k == 0)
    n = sum(m for m, _ in chains)
    A, b = [], []
    for m, w in chains:
        first = len(A)
        for i in range(m):
            A.append([F(1, m) if first <= j < first + i else F(0) for j in range(n)])
            b.append(w / m)
    return A, b


def compress(A, b):
    n = len(b)
    c = mv(A, [1] * n)
    f = mv(A, c)
    group = [i for i in range(n) if c[i] == F(1, 2) and b[i]]
    assert all(b[i] > 0 for i in group)
    T = [[F(i == j) for j in range(n)] for i in range(n)]
    out = [F(0) if i in group else b[i] for i in range(n)]

    def two(I):
        k = I[-1]
        t = f[k]
        E = sum(b[i] * (f[i] - t) for i in I)
        V = sum(b[i] * (f[i] - t)**2 for i in I)
        j = next(i for i in reversed(I) if f[i] != t)
        s, a = t + V / E, E**2 / V
        a1 = sum(b[i] for i in I) - a
        assert a > 0 and a1 > 0
        T[j] = [b[i] * (f[i] - t) / (a * (s - t)) if i in I else F(0) for i in range(n)]
        T[k] = [b[i] * (s - f[i]) / (a1 * (s - t)) if i in I else F(0) for i in range(n)]
        out[j], out[k] = a, a1

    k = group[-1]
    split = max(h for h, i in enumerate(group) if f[i] != f[k]) + 1
    if sum(b[i] * (f[i] - f[k]) for i in group):
        two(group)
    else:
        two(group[:split])
        S = group[split:]
        out[k] = sum(b[i] for i in S)
        T[k] = [b[i] / out[k] if i in S else F(0) for i in range(n)]

    assert all(T[i][i] and not any(T[i][i+1:]) for i in range(n))
    assert mv(T, [1] * n) == [1] * n and mv(T, c) == c
    TT = list(zip(*T))
    assert mv(TT, out) == b
    assert mv(TT, had(out, mv(T, f))) == had(b, f)

    def right_solve(row):  # return x with x*T = row
        x = row.copy()
        for i in reversed(range(n)):
            x[i] /= T[i][i]
            for j in range(i):
                if T[i][j]:
                    x[j] -= x[i] * T[i][j]
        assert mv(TT, x) == row
        return x

    AT = list(zip(*A))
    new = [right_solve(mv(AT, row)) for row in T]
    assert all(not any(new[i][i:]) for i in range(n))
    assert mv(new, [1] * n) == c
    return new, out, len(group), tuple(out[i] for i in group if out[i]), len(group) - split


if __name__ == "__main__":
    fixtures = [((2, 3, 4, 5, 6), (), (20, 3, (F(169, 12), F(45, 4)), 1)),
                ((1, 3, 5, 7, 9), ((2, 2), (6, 18)) + ((4, 1),)*4,
                 (49, 6, (F(1), F(3), F(1)), 4))]
    for free, fixed, expected in fixtures:
        A, b = euler(free, fixed)
        B, w, count, weights, trailing = compress(A, b)
        assert (len(b), count, weights, trailing) == expected
        checks = order5(A, b), order5(B, w)
        print(f"{len(b)} stages: clock 1/2 {count}->{len(weights)}, "
              f"trailing equal {trailing}, weights {','.join(map(str, weights))}, "
              f"rooted checks {checks[0]}/{checks[1]}, exact order 5")
