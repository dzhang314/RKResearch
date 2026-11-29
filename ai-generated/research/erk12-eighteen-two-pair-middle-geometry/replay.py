"""Exact scalar replay for the two-pair middle geometry.

Only standard-library rational arithmetic and a fixed prime are used.
Polynomial coefficient lists are ascending. This does not check the
written rooted tableau deduction.
"""
from fractions import Fraction as Q


def trim(a):
    a = list(a)
    while len(a) > 1 and not a[-1]:
        a.pop()
    return a


def add(a, b):
    r = [0] * max(len(a), len(b))
    for i, v in enumerate(a):
        r[i] += v
    for i, v in enumerate(b):
        r[i] += v
    return trim(r)


def scale(a, k):
    return trim([v * k for v in a])


def mul(a, b):
    r = [0] * (len(a) + len(b) - 1)
    for i, u in enumerate(a):
        for j, v in enumerate(b):
            r[i + j] += u * v
    return trim(r)


def mon(k):
    return [0] * k + [1]


def ev(a, x):
    r = 0
    for v in reversed(a):
        r = r * x + v
    return r


def J(a):
    return [0] + [Q(v, i + 1) for i, v in enumerate(a)]


def rem(a, b):
    a = trim(a)
    while len(a) >= len(b):
        k = Q(a[-1], b[-1])
        a = add(a, mul(mon(len(a)-len(b)), scale(b, -k)))
    return a


D = [-1, 20, -120, 300, -330, 132]
L = [1, -42, 420, -1680, 3150, -2772, 924]
assert [Q((i + 1) * L[i + 1], 42) for i in range(6)] == D
assert ev(D, 0) == -1 and ev(D, 1) == 1
assert ev(L, 0) == ev(L, 1) == 1
assert all(ev(J(mul(D, mon(k + 1))), 1) ==
           ev(J(mul(D, mon(k + 2))), 1) for k in range(5))

# Coefficient of X^i in the generic synthetic quotient D(X)/(X-a).
rows = [D[i + 1:] for i in range(5)]
# Compute 60 * integral_0^a X quotient(X) / a^2 as an exact polynomial.
omitted = [0]
for i, row in enumerate(rows):
    omitted = add(omitted, scale(mul(mon(i), row), 60 // (i + 2)))
assert omitted == [600, -6000, 19500, -25410, 11484]
assert 60 % 181 != 0 and D[-1] % 181 != 0
p = 181
roots = [x for x in range(p) if ev(D, x) % p == 0]
assert roots == [52, 81, 91, 101, 130] and len(roots) == len(D) - 1
values = [ev(omitted, x) % p for x in roots]
assert all(values) and all(roots)
inv2 = pow(2, -1, p)
assert not set(roots) & {(x + inv2) % p for x in roots}
print("mod 181 roots and 60-scaled omitted quotients:", list(zip(roots, values)))
print("degree-preserving half-shift root sets are disjoint")

# Exact rational verification of the fixed 5x5 model matrices in
# the quotient by D. This construction requires no numerical roots.
def pint(f):
    return ev(J(f), 1)


def inner(f, g):
    fg = mul(f, g)
    return pint(fg) - Q(ev(fg, 0) + ev(fg, 1), 42)


def j0(f):
    anchored = add(f, scale(D, ev(f, 0)))
    return rem(J(anchored), D)


def j1(f):
    anchored = add(f, scale(D, -ev(f, 1)))
    return rem(add([pint(anchored)], scale(J(anchored), -1)), D)


for i in range(5):
    f = mon(i)
    check = add([inner(f, [1])], scale(L, -inner(f, L)))
    assert add(j0(f), j1(f)) == rem(check, D)
    for j in range(5):
        g = mon(j)
        assert inner(j0(f), g) == inner(f, j1(g))
print("exact positive-node integration adjoint and rank-two symmetric part checked")

