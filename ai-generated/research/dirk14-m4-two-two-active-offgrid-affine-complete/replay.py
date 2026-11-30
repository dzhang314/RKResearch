#!/usr/bin/env python3
"""Check six self-centered nonzero primitive reads at four fully split places."""
from math import isqrt, lcm, prod

try:
    from flint import fmpz_poly
except ImportError:
    fmpz_poly = None

D = (1, -27, 225, -825, 1485, -1287, 429)
G = (0, *D)
PRIMES = (1237, 1361, 202751, 202987)
EXPECTED = (1016, 1237, 106759, 39960)


def evaluate(f, x, p):
    a = 0
    for c in reversed(f):
        a = (a*x+c) % p
    return a


def linear_mul(f, x, p):
    out = [0]*(len(f)+1)
    for j, c in enumerate(f):
        out[j] = (out[j]-x*c) % p
        out[j+1] = (out[j+1]+c) % p
    return out


def run(p, expected):
    assert p > 7 and all(p%d for d in range(2, isqrt(p)+1))
    roots = tuple(x for x in range(p) if evaluate(D, x, p) == 0)
    assert len(roots) == 6 and 0 not in roots and 1 not in roots
    Gmod = [c%p for c in G]
    denom = lcm(*range(1, 8))
    assert denom%p
    values = []
    for a in roots:
        f = [D[-1]]
        for x in (0, *roots):
            if x != a:
                f = linear_mul(f, x, p)
        assert linear_mul(f, a, p) == Gmod and evaluate(f, a, p)
        got = sum(c*pow(a,j+1,p)*pow(j+1,-1,p) for j,c in enumerate(f))%p
        # Independent integral common-denominator primitive, evaluated by Horner.
        coeff = [0, *(c*(denom//(j+1)) for j,c in enumerate(f))]
        assert evaluate(coeff,a,p) == (got*denom)%p
        if fmpz_poly is not None:
            assert int(fmpz_poly(coeff)(a))%p == (got*denom)%p
        assert got, (p,a,"self-centered primitive")
        values.append(got)
    result = prod(values)%p
    assert result == expected
    print(f"{p}: six nonzero J[G/(x-a)](a) contacts, product {result}.")


if __name__ == "__main__":
    for prime, outcome in zip(PRIMES, EXPECTED, strict=True):
        run(prime, outcome)
    print("Primitive contacts checked by integral Horner"
          + (" and independent FLINT." if fmpz_poly is not None else "."))
