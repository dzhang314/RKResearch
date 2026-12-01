"""Exact characteristic-zero obstruction; see README for the integral lift.

Integer modular arithmetic only. Check polynomial and pointwise determinants
by independent algorithms, on all twenty ordered distinct root pairs.
"""
from itertools import permutations
from functools import reduce

D = [-1, 20, -120, 300, -330, 132]


def value(coeffs, x, p):
    acc = 0
    for a in reversed(coeffs):
        acc = (x * acc + a) % p
    return acc


def trim(c):
    while c and c[-1] == 0:
        c.pop()
    return c


def add(a, b, p):
    c = [0] * max(len(a), len(b))
    for i, x in enumerate(a):
        c[i] = x
    for i, y in enumerate(b):
        c[i] = (c[i] + y) % p
    return trim(c)


def mul(a, b, p):
    if not a or not b:
        return []
    c = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i+j] = (c[i+j] + x*y) % p
    return trim(c)


def remainder(a, b, p):
    a = trim([x % p for x in a])
    b = trim([x % p for x in b])
    assert b
    invert = pow(b[-1], -1, p)
    while len(a) >= len(b):
        off = len(a) - len(b)
        scale = a[-1] * invert % p
        for j, y in enumerate(b):
            a[off+j] = (a[off+j] - scale*y) % p
        trim(a)
    return a


def gcd(a, b, p):
    while b:
        a, b = b, remainder(a, b, p)
    return [q * pow(a[-1], -1, p) % p for q in a] if a else []


def det_numeric(M, p):
    T = [row[:] for row in M]
    result = 1
    for j in range(len(T)):
        i = next((i for i in range(j, len(T)) if T[i][j]), None)
        if i is None:
            return 0
        if i != j:
            T[j], T[i] = T[i], T[j]
            result = -result
        pivot = T[j][j]
        result = result * pivot % p
        inv = pow(pivot, -1, p)
        for i in range(j+1, len(T)):
            q = T[i][j] * inv % p
            for m in range(j, len(T)):
                T[i][m] = (T[i][m] - q*T[j][m]) % p
    return result % p


PERMS = [(s, (-1)**sum(s[i] > s[j] for i in range(5) for j in range(i+1, 5)))
         for s in permutations(range(5))]


def det_polynomial(M, p):
    signed_terms = []
    for sigma, sign in PERMS:
        term = reduce(lambda u, v: mul(u, v, p),
                      (M[i][sigma[i]] for i in range(5)), [sign % p])
        signed_terms.append(term)
    result = reduce(lambda u, v: add(u, v, p), signed_terms, [])
    # Six interpolation points uniquely compare polynomials of degree <=5.
    for k in range(6):
        assert value(result, k, p) == det_numeric(
            [[value(e, k, p) for e in row] for row in M], p)
    return result


def check(p):
    assert all(p % d != 0 for d in range(2, 1 + int(p**0.5)))
    assert 132 % p != 0 and p > 7
    roots = [a for a in range(p) if not value(D, a, p)]
    assert len(roots) == 5 and 0 not in roots and 1 not in roots
    monomial_rems = [(remainder([0]*n+[1], D, p)+[0]*5)[:5] for n in range(8)]
    integral_xd = [0, 0] + [q*pow(j+2, -1, p) % p for j, q in enumerate(D)]
    passed = 0
    leaders = []
    for a in roots:
        M = [[[
            monomial_rems[j+2][i]*pow(j+2, -1, p) % p,
            (a*monomial_rems[j+1][i]-monomial_rems[j+2][i]) % p,
        ] for j in range(5)] for i in range(5)]
        det = det_polynomial(M, p)
        assert len(det) == 5 and det[4] != 0
        leaders.append(det[4])
        for b in roots:
            if a == b:
                continue
            def integral(x, j):
                return (pow(x, j+3, p)*pow(j+3, -1, p) -
                        a*pow(x, j+2, p)*pow(j+2, -1, p))
            N = [[(integral(a, j)*value(integral_xd, b, p) -
                   integral(b, j)*value(integral_xd, a, p)) % p] for j in range(5)]
            minors = [det] + [det_polynomial(M[:i]+[N]+M[i+1:], p) for i in range(5)]
            assert all(len(f) <= 5 for f in minors)
            assert reduce(lambda u,v: gcd(u,v,p), minors) == [1], (p,a,b)
            passed += 1
    assert passed == 20
    print(f"prime={p} D roots={roots} k^4 leaders={leaders}")
    print(f"prime={p} ordered distinct pairs={passed}; gcd of all six exact minors=1")


if __name__ == "__main__":
    check(181)
    check(491)
