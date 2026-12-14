"""Check every rooted equation through order six over the rationals."""
from fractions import Fraction as F
from functools import lru_cache
from math import prod

A = tuple(tuple(map(F, row)) for row in (
    (),
    ("1/3",),
    (0, "2/3"),
    ("1/12", "1/3", "-1/12"),
    ("-1/16", "9/8", "-3/16", "-3/8"),
    (0, "9/8", "-3/8", "-3/4", "1/2"),
    ("-1/2", "3/2", 0, 0, 0, 0),
    ("29/4", -24, "63/4", 18, 0, -16, 0),
))
b = tuple(map(F, ("11/120", 0, "27/40", "27/40", "-4/15", "-4/15", "1/12", "1/120")))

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

def verify(A, b, primes):
    assert len(A) == len(b) and all(len(row) == i for i, row in enumerate(A))
    @lru_cache(None)
    def phi(t):
        return tuple(
            prod(sum(x * w for x, w in zip(row, phi(child))) for child in t)
            for row in A
        )

    def read(t):
        return sum(x * w for x, w in zip(b, phi(t)))

    for x in (*b, *(x for row in A for x in row)):
        d = x.denominator
        for prime in primes:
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


# Butcher's rational seven-stage arrays, p. 192.
A11 = A[:6] + (tuple(map(F, ("9/44", "-9/11", "63/44", "18/11", 0, "-16/11"))),)
b11 = b[:6] + (F(11, 120),)
A13 = tuple(tuple(map(F, row)) for row in (
    (), ("1/2",), ("2/9", "4/9"), ("7/36", "2/9", "-1/12"),
    ("-35/144", "-55/36", "35/48", "15/8"),
    ("-1/360", "-11/36", "-1/8", "1/2", "1/10"),
    ("-41/260", "22/13", "43/156", "-118/39", "32/195", "80/39"),
))
b13 = tuple(map(F, ("13/200", 0, "11/40", "11/40", "4/25", "4/25", "13/200")))

if __name__ == "__main__":
    from argparse import ArgumentParser
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--seven", action="store_true", help="verify both rational seven-stage arrays")
    if parser.parse_args().seven:
        for rows, weights, prime in ((A11, b11, 11), (A13, b13, 13)):
            print(f"Seven stages, extra prime {prime}:")
            verify(rows, weights, (2, 3, 5, prime))
    else:
        verify(A, b, (2, 3, 5))
