"""Check every rooted equation for the ERK6 seed and its fixed-prefix ERK7 extension."""
from fractions import Fraction as F
from functools import lru_cache
from math import prod
from sys import argv

A = tuple(tuple(map(F, row)) for row in (
    (),
    ("1/3",),
    (0, "2/3"),
    ("1/12", "1/3", "-1/12"),
    ("7/4", -9, "9/4", 6),
    ("-3/64", "9/8", "-9/64", "-27/64", "-1/64"),
    ("-65/4", 81, "9/4", -33, -1, -32),
))
b = tuple(map(F, ("11/120", 0, "27/40", "27/40", "1/12", "-8/15", "1/120")))

@lru_cache(None)
def forest(n, lower=None):
    if n == 0:
        return ((),)
    return tuple(
        (t,) + rest
        for j in range(1, n + 1) for t in trees(j)
        if lower is None or lower <= t
        for rest in forest(n - j, t)
    )

@lru_cache(None)
def trees(n):
    return forest(n - 1)

@lru_cache(None)
def size(t):
    return 1 + sum(map(size, t))

@lru_cache(None)
def factorial(t):
    return size(t) * prod(map(factorial, t))

@lru_cache(None)
def phi(matrix, t):
    return tuple(
        prod(sum(x * w for x, w in zip(row, phi(matrix, child))) for child in t)
        for row in matrix
    )

def read(t, matrix=A, weights=b):
    return sum(x * w for x, w in zip(weights, phi(matrix, t)))

for x in (*b, *(x for row in A for x in row)):
    d = x.denominator
    for prime in (2, 3, 5):
        while d % prime == 0:
            d //= prime
    assert d == 1

for n, expected in enumerate((1, 1, 2, 4, 9, 20), start=1):
    ts = trees(n)
    assert len(ts) == len(set(ts)) == expected
    assert all(factorial(t) * read(t) == 1 for t in ts)
    print(f"order {n}: {len(ts)} exact conditions")
tall = ()
for _ in range(6):
    tall = (tall,)
assert read(tall) == F(-1, 2160)
assert factorial(tall) * read(tall) - 1 == F(-10, 3)
print("order seven tall-tree defect: -10/3")

if argv[1:] == ["--extend-seven"]:
    extension = A + tuple(tuple(map(F, row.split())) for row in (
        "739/15360 9/64 2211/5120 2877/5120 -767/15360 -53/60 1/1280",
        "-41729/2880 513/8 17021/320 2479/64 -22151/2880 -10339/90 7/40 -56/3",
        "1/1152 -1/24 363/640 -623/1920 -1151/51840 -223/1080 67/12960 70/81 -1/108",
    ))
    weights = tuple(map(F, ("53/840 0 -27/280 -171/280 83/2100 454/735 "
                            "19/4200 512/735 -2/245 72/245").split()))
    assert tuple(map(sum, extension[7:])) == (F(1, 4), F(1, 2), F(5, 6))
    assert all(len(row) == i for i, row in enumerate(extension))
    for x in (*weights, *(x for row in extension for x in row)):
        assert (5040**8) % x.denominator == 0
    for n, expected in enumerate((1, 1, 2, 4, 9, 20, 48), start=1):
        ts = trees(n)
        assert len(ts) == len(set(ts)) == expected
        assert all(factorial(t) * read(t, extension, weights) == 1 for t in ts)
        print(f"extension order {n}: {len(ts)} exact conditions")
    witness = ((),) * 7
    assert size(witness) == 8
    assert factorial(witness) * read(witness, extension, weights) - 1 == F(-1, 2268)
    print("extension order eight cleared defect: -1/2268")
