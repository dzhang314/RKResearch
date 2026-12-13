#!/usr/bin/env python3
"""Recompute the order tests on the actual (unscaled) tableau.

Only the algebraic tableau constructor is taken from verify.py. Its binary
word traversal and normalized moment comparisons are not used below.
"""
from functools import cache
from math import prod
from pathlib import Path
from runpy import run_path

data = run_path(str(Path(__file__).with_name("verify.py")))
P = data["Pq"]
mod = data["w"]
one, zero = P([1]), P([])
b = data["b"]
z = data["Z"]
g, zi, _ = z.xgcd(mod)
assert g == one and (z * zi) % mod == one
A = [[(zi * x) % mod for x in row] for row in data["Bfinal"]]
assert all(A[i][i] == zi for i in range(10))
assert all(not A[i][j] for i in range(10) for j in range(i + 1, 10))
assert [sum(row, zero) % mod for row in A] == [
    (c * zi) % mod for c in data["Xv"]
]

@cache
def trees(n):
    if n == 1:
        return {()}
    smaller = sorted((m, t) for m in range(1, n) for t in trees(m))
    def children(total, start):
        if total == 0:
            yield ()
            return
        for i in range(start, len(smaller)):
            m, t = smaller[i]
            if m > total:
                break
            for tail in children(total-m, i):
                yield (t,) + tail
    return set(children(n-1, 0))

@cache
def order(t):
    return 1 + sum(map(order, t))

@cache
def tf(t):
    return order(t) * prod(map(tf, t))

@cache
def word_tree(t):
    return sum(bool(u) for u in t) <= 1 and all(map(word_tree, t))

def A_mul(v):
    return tuple(sum((a*x for a,x in zip(row, v)), zero) % mod for row in A)

@cache
def phi(t):
    rows = [A_mul(phi(u)) for u in t]
    if not rows:
        return (one,) * 10
    return tuple(prod(col, start=one) % mod for col in zip(*rows))

def error(t):
    e = sum((x*y for x,y in zip(b, phi(t))), zero) % mod
    return tf(t) * e - one

assert tuple(len(trees(n)) for n in range(1, 9)) == (1, 1, 2, 4, 9, 20, 48, 115)
word = {t for n in range(1, 9) for t in trees(n) if word_tree(t)}
assert len(word) == 128
assert not any(map(error, word))
assert not any(error(t) for n in range(1, 5) for t in trees(n))
fork = (((),), ((),))
tall = ()
for _ in range(8):
    tall = (tall,)
assert not word_tree(fork) and word_tree(tall)
for t in (fork, tall):
    assert tf(t) == (20 if t == fork else 362880)
    e = error(t)
    g, r, _ = e.xgcd(mod)
    assert g == one and (r * e) % mod == one
print("unscaled tableau audit: 128 distinct word trees and 8 ordinary trees pass; order-5 fork and order-9 tall defects are units")
