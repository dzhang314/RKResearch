"""Exact causal polynomials for the earliest independent origin return."""
from math import prod

from sympy import QQ
from sympy.polys.fields import field
from sympy.polys.rings import ring

F, r, x = field("r x", QQ)
zero, one = F.zero, F.one
P, t = ring("t", F)


def ev(p, y):
    return sum((a * (y**i if i else one) for (i,), a in p.items()), zero)


def primitive(p, y):
    return sum((a * y**(i + 1) / (i + 1) for (i,), a in p.items()), zero)


def dot(a, b):
    return sum((u * v for u, v in zip(a, b)), zero)


def cardinal(y, xs):
    return prod((t - u) / (y - u) for u in xs if u != y)


def interp(pairs):
    xs = [y for y, _ in pairs]
    return sum((a * cardinal(y, xs) for y, a in pairs), P.zero)


def defect(ts, p, y):
    return sum((a * ev(ts[j], y) for (j,), a in p.items()), zero)


def action(ts, p, y, h):
    return primitive(p, y) + h * defect(ts, p, y)


def read_mark(ts, xs, hs, j, y):
    """Three h coefficients for the actual marked action at new site y."""
    c = prod(t - u for u in xs)
    cval = ev(c, y)
    hp = interp([(u, u**j * h) for u, h in zip(xs, hs)])
    hval = ev(hp, y)
    jval, kval = primitive(c, y), defect(ts, c, y)
    return [
        primitive(hp, y) - hval * jval / cval,
        defect(ts, hp, y) + (y**j * jval - hval * kval) / cval,
        y**j * kval / cval,
    ]


def head():
    q = -r**2 * (r - 2) / (6 * (2*r - 1))
    k = (q - r**3 / 6) / (1 - r)
    d = r / 2 - k / r
    xs, hs = [zero, one, r, zero], [zero, one/6, q, one]
    ts = [P.zero, P.zero, P.one, 1 + r + (one/2-r) * t]
    mark0 = one/2 + (t-1) * (d + k/(6*q) - one/2) / (r-1)
    a1, a2 = 1/(1-r), 1/(r*(r-1))
    a0 = ev(mark0, zero) - a1/6 - a2*q
    rows = [[zero], [one/2, one/2], [r-d-k, k, d], [-a0-a1-a2, a1, a2, a0]]
    ts.append(interp([
        (xs[i], (dot(rows[i], [u**4 for u in xs]) - xs[i]**5 / 5) / hs[i])
        for i in range(1, 4)
    ]))
    mark1 = interp([
        (xs[i], dot(rows[i], [u*h for u, h in zip(xs, hs)]) / hs[i])
        for i in range(1, 4)
    ])
    return xs, hs, rows, ts, [mark0, mark1]


def build():
    xs, hs, rows, ts, marks = head()
    z = -r*(r+1) / (r*r-4*r+1)
    c = t*(t-1)*(t-r)
    hz = -primitive((t-z)*c, z) / defect(ts, (t-z)*c, z)
    xs.append(z)
    hs.append(hz)

    sites = [zero, one, r, z]
    a = [action(ts, cardinal(y, sites), z, hz) for y in sites]
    a.insert(3, zero)
    split = hz * ev(marks[0], z) - dot(a, hs)
    a[0] -= split
    a[3] += split
    rows.append(a)
    ts.append(interp([
        (xs[i], (dot(rows[i], [u**5 for u in xs]) - xs[i]**6 / 6) / hs[i])
        for i in range(1, 5)
    ]))
    marks.append(interp([
        (xs[i], dot(rows[i], [u*u*h for u, h in zip(xs, hs)]) / hs[i])
        for i in range(1, 5)
    ]))
    return xs, hs, rows, ts, marks


def verify(xs, hs, rows, ts, marks):
    assert [p.degree() for p in ts[3:]] == [1, 2, 3]
    assert [p.degree() for p in marks] == [1, 2, 3]
    assert len(rows) == len(xs) == len(hs) == 5
    for i, row in enumerate(rows):
        assert len(row) == i + 1
        u, h = xs[i], hs[i]
        for j, p in enumerate(ts):
            v = [y**j if j else one for y in xs[:i+1]]
            assert dot(row, v) == u**(j+1)/(j+1) + h*ev(p, u)
        for j, p in enumerate(marks):
            v = [(y**j if j else one)*s for y, s in zip(xs[:i+1], hs)]
            assert dot(row, v) == h*ev(p, u)
