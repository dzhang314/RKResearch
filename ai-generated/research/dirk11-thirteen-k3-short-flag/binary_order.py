"""Nakagawa binary-order multiplication with four integer convolutions."""
from math import gcd
from flint import fmpz_poly


def coeff(poly, i):
    return poly[i] if i <= poly.degree() else 0


def binary_product(f, a, b):
    """Return coordinates in (1, zeta_1, ..., zeta_(n-1)).

    f is [f_0, ..., f_n] with f_0 the leading coefficient of D360.
    zeta_i = sum(f[j]*z**(i-j) for j in range(i)), zeta_n = -f_n.
    """
    n = len(f) - 1
    assert len(a) == len(b) == n
    A = fmpz_poly([0, *a[1:]])
    B = fmpz_poly([0, *b[1:]])
    reverse = fmpz_poly(f[::-1])
    ar, br = A * reverse, B * reverse
    lo = fmpz_poly(ar.coeffs()[:n+1])
    hi = fmpz_poly([0] * (n+1) + br.coeffs()[n+1:])
    diff = A * hi - B * lo
    scalar = a[0] * b[0] - f[-1] * coeff(diff, 2*n)
    return [scalar] + [
        a[0] * b[i] + b[0] * a[i] + coeff(diff, n+i)
        for i in range(1, n)
    ]


def from_power_basis(f, p):
    """Return (binary-order numerator, positive integer denominator).

    p is a power-basis list of degree less than n.
    """
    n = len(f) - 1
    assert 0 < len(p) <= n and f[0] > 0
    degree = len(p) - 1
    denominator = f[0] ** degree
    out = [0] * n
    out[0] = denominator * p[0]
    for i in range(degree, 0, -1):
        value = denominator * p[i] - sum(out[j] * f[j-i] for j in range(i+1, degree+1))
        out[i], rem = divmod(value, f[0])
        assert rem == 0
    content = gcd(denominator, *out)
    return [x // content for x in out], denominator // content
