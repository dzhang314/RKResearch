#!/usr/bin/env python3
"""Exact split-prime replay of the five new double-pole ratio tests."""

p = 181
assert all(p % j for j in range(2, 14))  # sqrt(181) < 14
roots = [52, 81, 91, 101, 130]
D = [-1, 20, -120, 300, -330, 132]

def value(f, x):
    return sum(a * pow(x, j, p) for j, a in enumerate(f)) % p

def diff(f):
    return [j*a for j, a in enumerate(f) if j]

def div(a, b):
    return a * pow(b % p, -1, p) % p

Dp, Dpp = diff(D), diff(diff(D))
assert D[-1] % p and len(set(roots)) == 5
assert all(x not in (0, 1) and not value(D, x) and value(Dp, x) for x in roots)

def first(x, y):
    if x == y:
        return (div(2, x) + div(value(Dpp, x), 2*value(Dp, x))) % p
    return div(x*x*value(Dp, x), y*y*value(Dp, y)*(x-y))

H = [[first(x, y) for y in roots] for x in roots]
square = [[sum(H[i][j]*H[j][k] for j in range(5)) % p
           for k in range(5)] for i in range(5)]
ratios = [[div(square[i][k], H[i][k]) for i in range(5) if i != k]
          for k in range(5)]
formula = [[(div(2, 1-x)-div(2, x-y)+div(2, y)) % p
            for x in roots if x != y] for y in roots]
assert ratios == formula == [[52, 62, 179, 130], [165, 116, 170, 179],
                             [173, 63, 116, 62], [38, 172, 63, 52],
                             [143, 38, 173, 165]]
assert all(len(set(row)) == 4 for row in ratios)
print("PASS: 5 split roots, 20 guarded H²/H ratios and 5 nonconstant columns mod 181")
