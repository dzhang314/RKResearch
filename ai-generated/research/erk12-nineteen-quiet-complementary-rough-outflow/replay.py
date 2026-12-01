"""Exact quiet complementary p fixed outflow gate."""
from fractions import Fraction as Q
from itertools import permutations
from math import isqrt, prod

PRIME = 181
XI = (52, 81, 91, 101, 130)
D = (-1, 20, -120, 300, -330, 132)
F = (0, *D)


def ev(poly, x):
    return sum(t * x**i for i, t in enumerate(poly))


def jacobi_div(poly, x):
    """(poly(X)-poly(x))/(X-x), exact at the true root."""
    result = [0] * (len(poly) - 1)
    result[-1] = poly[-1]
    for i in range(len(result) - 2, -1, -1):
        result[i] = poly[i + 1] + x * result[i + 1]
    return result


def deriv(poly):
    return [i * poly[i] for i in range(1, len(poly))]


def J(poly):
    return [Q(0)] + [Q(coef, i+1) for i, coef in enumerate(poly)]


def md(x):
    x = Q(x)
    assert x.denominator % PRIME
    return x.numerator * pow(x.denominator, -1, PRIME) % PRIME


def unit(x):
    assert md(x)
    return x


def lin(x, y, u, v, z):
    return (z-y)*u/Q(unit(x-y)) + (z-x)*v/Q(unit(y-x))


def main():
    assert all(PRIME % a for a in range(2, isqrt(PRIME) + 1))
    assert len(set([0, 1, *XI])) == 7 and 132 % PRIME
    assert all(ev(D, z) % PRIME == 0 for z in XI)
    assert all(md(a) for a in range(1, 10))
    hull = [-F[0]] + [F[i-1] - F[i] for i in range(1, len(F))] + [F[-1]]
    card = {a: [Q(u, unit(ev(deriv(hull), a)))
                for u in jacobi_div(hull, a)] for a in XI}
    wt = {a: unit(ev(J(card[a]), 1)) for a in XI}
    jf = J(F)
    f = {a: unit(ev(jf, a)) for a in XI}
    out = []
    for p, a, b, c, d in permutations(XI):
        jp, j2p = J(card[p]), J(J(card[p]))
        def U1(z):
            return ev(jp, z) - f[z] * ev(jp, p) / f[p]
        def U2(z):
            return ev(j2p, z) - f[z] * lin(
                p, a, ev(j2p, p)/f[p], ev(j2p, a)/f[a], z)
        s = {z: 1/Q(unit(ev(deriv(jacobi_div(D, p)), z) * U1(z)))
             for z in (a, b, c, d)}
        yc, yd = 1-c, unit(1-d)
        gd = -wt[d] * yd**2 / 2
        gc = wt[c] * yc**2 * (Q(yc, yd) - Q(3, 2))
        gb = s[b] * lin(c, d, gc/s[c], gd/s[d], b)
        out.append(md(gb*U2(b) + gc*U2(c) + gd*U2(d)))
    assert len(out) == 120 and all(out) and prod(out) % PRIME == 148
    miss = [md(ev(J(jacobi_div(F, t)), p)) for p, t in permutations(XI, 2)]
    ratio = [md(2*(1-c)-3*(1-d)) for c, d in permutations(XI, 2)]
    assert len(miss) == 20 and all(miss) and prod(miss) % PRIME == 141
    assert len(ratio) == 20 and all(ratio) and prod(ratio) % PRIME == 119
    print("120 rough-outflow gates (148); 20 missed first taps (141); "
          "20 penultimate ratios (119); modulo 181")


if __name__ == "__main__":
    main()
