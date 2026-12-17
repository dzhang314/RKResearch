#!/usr/bin/env python3
"""Exact matched affine/cascade checks using the existing compression fixture."""
from fractions import Fraction as F
from pathlib import Path
from runpy import run_path

fixture = run_path(str(Path(__file__).with_name("positive-class-compression-replay.py")))
dot, mv, euler, compress = (fixture[name] for name in ("dot", "mv", "euler", "compress"))
A, b = euler((2, 3, 4, 5, 6))
B, w, *_ = compress(A, b)


def step(matrix, weights, rhs, t, y, h):
    rates = []
    for i, row in enumerate(matrix):
        ci = sum(row)
        yi = [v + h * sum(row[j] * rates[j][k] for j in range(i))
              for k, v in enumerate(y)]
        rates.append(rhs(t + h * ci, yi))
    return tuple(v + h * dot(weights, [r[k] for r in rates])
                 for k, v in enumerate(y))


def fork_weight(matrix, weights):
    f = mv(matrix, mv(matrix, [1] * len(weights)))
    return dot(weights, mv(matrix, [a*a for a in f]))


def cascade(_t, y):
    x, u, z, _ = y
    return (1, x, u*u, z)


def affine(t, y):
    x, u = y
    return (t*x + u + t*t, t*t*x - t*u + 1)


before, after = fork_weight(A, b), fork_weight(B, w)
assert after - before == F(1, 2496)
for h in [F(1), F(1, 7), -F(1, 9)]:
    old = step(A, b, cascade, F(0), [F(0)] * 4, h)
    new = step(B, w, cascade, F(0), [F(0)] * 4, h)
    assert old[:3] == new[:3] == (h, h*h/2, h**5/20)
    assert (old[3], new[3]) == (h**6 * before, h**6 * after)
    assert new[3] - old[3] == h**6 / 2496
    assert step(A, b, affine, F(1, 3), [F(2), F(-1)], h) == step(
        B, w, affine, F(1, 3), [F(2), F(-1)], h)
print(f"isolated elementary weight: {before} -> {after}; difference {after-before}")
print("exact cascade and time-dependent affine checks passed at three step sizes")
