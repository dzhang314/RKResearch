"""Exact scalar guards for the literal length-two forward comparison."""
from fractions import Fraction as F
from math import comb, isqrt, prod

cases = {
    6: (43, (2, 9, 22, 35, 42), 15, 22, F(1811, 20736)),
    7: (1237, (184, 435, 507, 731, 803, 1054), 335, 346, F(-4499, 117649)),
    8: (1033, (207, 235, 353, 517, 681, 799, 827), 542, 197, F(-7661429, 134217728)),
    9: (3529, (561, 1473, 1488, 1593, 1937, 2042, 2057, 2969), 2374, 433, F(1175441, 43046721)),
    10: (523, (20, 61, 212, 257, 262, 267, 312, 463, 504), 43, 278, F(5256348599, 128000000000)),
}


def evaluate(f, x, mod=None):
    r = 0
    for c in reversed(f):
        r = r*x+c
        if mod is not None:
            r %= mod
    return r


def omit(f, x, mod):
    quotient = [0]*(len(f)-1)
    quotient[-1] = f[-1] % mod
    for j in range(len(quotient)-2, -1, -1):
        quotient[j] = (f[j+1]+x*quotient[j+1]) % mod
    assert (f[0]+x*quotient[0]) % mod == 0
    return quotient


for q, (p, expected_roots, end, both, second_value) in cases.items():
    assert p > q and all(p % d for d in range(2, isqrt(p)+1))
    d = [k*(-1)**(q-k)*comb(q, k)*comb(q+k, k) for k in range(1, q+1)]
    assert d[-1] % p != 0
    roots = tuple(x for x in range(p) if evaluate(d, x, p) == 0)
    assert len(roots) == q-1 and roots == expected_roots
    assert all(x not in (0, 1) for x in roots)
    ends, entries = [], []
    for gamma in roots:
        anchored = [0]+omit(d, gamma, p)
        primitive = [0]+[c*pow(i+1, -1, p) % p
                          for i, c in enumerate(anchored)]
        ends.append(evaluate(primitive, 1, p))
        entries.extend(evaluate(primitive, x, p) for x in roots)
    assert all(ends) and all(entries)
    assert prod(ends) % p == end and prod(entries) % p == both
    x = F(q+1, 2*q)
    value = evaluate(d, x)/F(q*(q+1))
    assert value == second_value and value != 0
    print("order", 2*q, "prime", p, "roots", *roots)
    print("terminal", len(ends), end, "model", len(entries), both, "D at", x, value)
