#!/usr/bin/env python3
"""Fixed complementary quartic primitive rank at all ordered Lobatto roles."""
import itertools
import math
import sys

D = [1, -27, 225, -825, 1485, -1287, 429]
PRIMES = (1237, 1361)
EXPECTED = (702, 956)


def direct(p):
    def ev(a, t):
        y = 0
        for c in reversed(a):
            y = (y * t + c) % p
        return y

    def quo_linear(a, t):
        b = [0] * (len(a) - 1)
        b[-1] = a[-1] % p
        for k in range(len(b) - 2, -1, -1):
            b[k] = (a[k+1] + t * b[k+1]) % p
        assert (a[0] + t * b[0]) % p == 0
        return b

    def rem(a, z):
        a = [v % p for v in a]
        iv = pow(z[-1], -1, p)
        while len(a) >= len(z):
            k = len(a) - len(z)
            w = a[-1] * iv % p
            for j in range(len(z)):
                a[k+j] = (a[k+j] - w*z[j]) % p
            assert a[-1] == 0
            a.pop()
        return a + [0] * (len(z)-1-len(a))

    def prim(a, k):
        return [0] * (k+1) + [
            v * pow(j+k+1, -1, p) % p for j, v in enumerate(a)
        ]

    def det3(m):
        total = 0
        for perm in itertools.permutations(range(3)):
            inv = sum(perm[i] > perm[j] for i in range(3) for j in range(i+1, 3))
            total += (-1)**inv * math.prod(m[i][perm[i]] for i in range(3))
        return total % p

    roots = [t for t in range(p) if ev(D, t) == 0]
    assert len(roots) == 6
    product = 1
    for r, rho in itertools.permutations(roots, 2):
        z = quo_linear(quo_linear(D, r), rho)
        a = rem(prim(z, 1), z)
        b = rem([0] + a, z)
        c = rem(prim(z, 2), z)
        minor = det3([[a[j], b[j], c[j]] for j in range(3)])
        assert minor != 0
        product = product * minor % p
    return product


def standard(p):
    import sympy as s

    x = s.symbols("x")
    d = s.Poly(sum(a*x**j for j, a in enumerate(D)), x, modulus=p)
    roots = [r for r in range(p) if int(d.eval(r)) % p == 0]
    assert len(roots) == 6 and d.degree() == 6
    product = 1
    for r, rho in itertools.permutations(roots, 2):
        z = d.exquo(s.Poly((x-r)*(x-rho), x, modulus=p))
        assert z.degree() == 4

        def primitive(k):
            return s.Poly.from_dict(
                {(j+k+1,): int(a)*pow(j+k+1, -1, p) % p for (j,), a in z.terms()},
                x, modulus=p
            ).rem(z)

        a = primitive(1)
        b = (a*s.Poly(x, x, modulus=p)).rem(z)
        c = primitive(2)
        minor = int(s.Matrix([[int(f.nth(j)) for f in (a,b,c)] for j in range(3)]).det()) % p
        assert minor != 0
        product = product * minor % p
    return product


def main():
    mode = sys.argv[1] if len(sys.argv) > 1 else "standard"
    assert mode in ("standard", "direct")
    for p, expected in zip(PRIMES, EXPECTED):
        assert 429 % p != 0 and all(j % p != 0 for j in range(1, 8))
        product = (direct if mode == "direct" else standard)(p)
        assert product == expected
        print(f"Fixed complementary quartic primitive rank at all 30 ordered roles modulo {p}: nonzero minor product {product}.")


if __name__ == "__main__":
    main()
