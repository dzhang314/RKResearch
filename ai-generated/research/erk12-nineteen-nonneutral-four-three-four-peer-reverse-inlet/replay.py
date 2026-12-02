"""Exact fixed reflected two-thirds guard for the actual binary score case."""

from math import isqrt, prod


def run(p, expected):
    assert all(p % k for k in range(2,isqrt(p)+1))
    assert 132 % p and 3 % p
    D = lambda x: (((((132*x-330)*x+300)*x-120)*x+20)*x-1) % p
    roots = [x for x in range(p) if D(x) == 0]
    assert len(roots) == 5 and all(x not in (0,1) and not D(1-x) for x in roots)
    out = [D(2*x*pow(3,-1,p) % p) for x in roots]
    assert all(out) and prod(out) % p == expected
    print(f"EXACT {p}: five two-thirds fixed guards, product {expected}")


run(479,375)
run(1373,1068)
