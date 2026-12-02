"""No two interior Legendre derivative roots are in ratio two."""
from math import comb, isqrt, prod

cases = {
    6: (43, 32),
    7: (1237, 1127),
    8: (1033, 99),
    9: (3529, 2119),
    10: (523, 26),
}


def evaluate(f, x, p):
    value = 0
    for c in reversed(f):
        value = (value*x+c) % p
    return value


for q, (p, expected) in cases.items():
    assert p > q and all(p % i for i in range(2, isqrt(p)+1))
    d = [k*(-1)**(q-k)*comb(q, k)*comb(q+k, k) for k in range(1, q+1)]
    assert d[-1] % p
    roots = tuple(x for x in range(p) if evaluate(d, x, p) == 0)
    assert len(roots) == q-1 and all(x not in (0, 1) for x in roots)
    factors = [(v-2*u) % p for u in roots for v in roots]
    assert all(factors) and prod(factors) % p == expected
    print("order", 2*q, "prime", p, "pairs", len(factors), "product", expected)
