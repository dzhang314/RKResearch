"""Exact gates for actual packing in the quiet complementary chart."""
from fractions import Fraction as Q
from itertools import permutations
from math import isqrt, prod

D = (-1, 20, -120, 300, -330, 132)
F = (0, *D)
SPLITS = {181: (52, 81, 91, 101, 130),
          479: (64, 163, 240, 317, 416)}


def ev(poly, x):
    return sum(c*x**k for k, c in enumerate(poly))


def divlin(poly, x):
    """(poly(X)-poly(x))/(X-x), equal to the quotient at a root."""
    r = [0]*(len(poly)-1)
    r[-1] = poly[-1]
    for j in range(len(r)-2, -1, -1):
        r[j] = poly[j+1] + x*r[j+1]
    return r


def mul_lin(poly, x):
    return [-x*poly[0]] + [poly[i-1]-x*poly[i] for i in range(1, len(poly))] + [poly[-1]]


def J(poly):
    return [Q(0)] + [Q(a, i+1) for i, a in enumerate(poly)]


def derivative(poly):
    return [i*poly[i] for i in range(1, len(poly))]


def md(x, prime):
    x = Q(x)
    assert x.denominator % prime
    return x.numerator * pow(x.denominator, -1, prime) % prime


def unit(x, prime):
    assert md(x, prime)
    return x


def split(prime):
    xs = SPLITS[prime]
    assert all(prime % i for i in range(2, isqrt(prime)+1))
    assert 132 % prime and len(set([0, 1, *xs])) == 7
    assert all(ev(D, z) % prime == 0 for z in xs)
    return xs


def interp(nodes, values, prime):
    ans = [Q(0)]*len(nodes)
    for z, v in zip(nodes, values):
        p, lead = [1], 1
        for y in nodes:
            if y != z:
                p = mul_lin(p, y)
                lead *= z-y
        for j, coeff in enumerate(p):
            ans[j] += Q(v, unit(lead, prime))*coeff
    return ans


def det(mat, prime):
    mat = [[md(a, prime) for a in row] for row in mat]
    ans = 1
    for i in range(len(mat)):
        pivot = next((j for j in range(i, len(mat)) if mat[j][i]), None)
        if pivot is None:
            return 0
        if pivot != i:
            mat[i], mat[pivot] = mat[pivot], mat[i]
            ans = -ans
        ans = ans * mat[i][i] % prime
        inv = pow(mat[i][i], -1, prime)
        for j in range(i+1, len(mat)):
            m = mat[j][i]*inv
            mat[j] = [(u-m*v) % prime for u, v in zip(mat[j], mat[i])]
    return ans % prime


def res_cubic(a, b, prime):
    return det([[0]*j + poly + [0]*(2-j)
                for poly in (a, b) for j in range(3)], prime)


def fixed(prime):
    xs = split(prime)
    hull = mul_lin(F, 1)
    d_hull = derivative(hull)
    card = {z: [Q(a, unit(ev(d_hull, z), prime)) for a in divlin(hull, z)]
            for z in xs}
    jf = J(F)
    f = {z: unit(ev(jf, z), prime) for z in xs}
    def u1(p, z):
        jp = J(card[p])
        return ev(jp, z)-f[z]*ev(jp, p)/f[p]
    return xs, card, f, u1


def packing():
    prime = 181
    xs, _, f, u1 = fixed(prime)
    jq = {z: J(divlin(F, z)) for z in xs}
    leads, resultants = [], []
    def contact(p, r, z):
        k = ev(jq[z], r)/f[r]-ev(jq[z], p)/f[p]
        return u1(p, z)*k/Q(unit(z*(z-p), prime))
    for p, a, b in permutations(xs, 3):
        zs = [z for z in xs if z != p]
        ca = interp(zs, [contact(p, a, z) for z in zs], prime)
        leads.append(md(unit(ca[3], prime), prime))
        lead = unit(ca[3]*Q(b-p, unit(a-p, prime)), prime)
        zs = [z for z in zs if z != a]
        cb = interp(zs, [contact(p, b, z)-lead*z**3 for z in zs], prime) + [lead]
        resultants.append(res_cubic(ca, cb, prime))
    assert len(leads) == len(resultants) == 60
    assert all(leads) and prod(leads) % prime == 42
    assert all(resultants) and prod(resultants) % prime == 150
    print("60 cubic leaders 42; 60 Sylvester determinants 150 mod 181")


def tails():
    prime = 479
    xs, card, _, u1 = fixed(prime)
    w = {z: unit(ev(J(card[z]), 1), prime) for z in xs}
    constant, missed, matched4 = [], [], []
    for p, c, d in permutations(xs, 3):
        Gp = divlin(D, p)
        dg = derivative(Gp)
        yc, yd = 1-c, unit(1-d, prime)
        gc = w[c]*yc**2*(Q(yc, yd)-Q(3, 2))
        gd = -w[d]*yd**2/2
        lc = gc*ev(dg, c)*unit(u1(p, c), prime)
        ld = gd*ev(dg, d)*unit(u1(p, d), prime)
        constant.append(md(lc-ld, prime))
        for theta in xs:
            if theta not in (p, c, d):
                missed.append(md(lc*(d-theta)-ld*(c-theta), prime))
        t = Q(p, 2)
        a, b = ev(Gp, p)+4*ev(Gp, t), t*ev(Gp, p)+4*p*ev(Gp, t)
        matched4.append(md(lc*(d*a-b)-ld*(c*a-b), prime))
    assert list(map(len, (constant, missed, matched4))) == [60, 120, 60]
    assert all(all(block) for block in (constant, missed, matched4))
    assert [prod(block) % prime for block in (constant, missed, matched4)] == [105, 75, 53]
    print("60/120/60 tail guards 105,75,53 mod 479")


if __name__ == "__main__":
    packing()
    tails()
