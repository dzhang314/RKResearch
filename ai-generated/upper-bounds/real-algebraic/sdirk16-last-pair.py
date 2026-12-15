"""Final two live orders of the grouped SDIRK10 chart. Python 3 + SymPy."""
from itertools import product
from pathlib import Path
from runpy import run_path

import sympy as s

if not __debug__:
    raise RuntimeError("Assertions are part of this certificate.")

base = Path(__file__).resolve().parent
p = run_path(str(base / "sdirk16-three-fresh.py"))
r = run_path(str(base / "sdirk16-regular-close.py"))
from witness import Ball, dot, hull
b, y, z, x, E, L, m, one, D, d, roots, tail, phi, univariate = (
    p[k] for k in "b y z x E L m one D d roots tail phi univariate".split())
I, grid = r["I"], r["grid"]
assert grid == 16


def reduced(f):
    h = s.Poly(f(b, y, z), z, domain=s.ZZ[b, y])
    assert h.degree() == 2
    return h.prem(L).as_expr()


A = [reduced(f) for f in tail]
assert s.Poly(E, b, y).degree_list() == (20, 10)
assert [s.Poly(h, b, y).degree_list() for h in A] == [(27, 17)]*4+[(28, 18)]

# Verify a common divisor for the whole cofactor family, including degree loss.
divisor = s.Poly(0, b, domain=s.ZZ)
for t in range(1, 42):
    q = p["project"](E, sum(t**i*h for i, h in enumerate(A)))
    assert q.degree() <= 540
    if t <= 2:
        divisor = divisor.gcd(q).primitive()[1]
    else:
        assert q.rem(divisor).is_zero
assert divisor.degree() == 483
print("Universal divisor degree 483, projected degree at most 540.")

# Previous terminal tests were independent of the third site. Revisit only
# those fibers at zeros of the divisor which were not already excluded there.
covered = p["candidates"]*s.Poly(3*b*D*d, b, domain=s.ZZ)
special = divisor.sqf_part()
special = special.exquo(special.gcd(covered))
assert special.degree() == 14
count = fibers = 0
for g, _ in s.factor_list(special)[1]:
    py = univariate(E, y, g.as_expr())
    pz = univariate(p["Z"], z, g.as_expr())
    for (lo, hi), mult in g.intervals(eps=s.Rational(1, 2**310)):
        assert mult == 1
        bb = Ball(int(s.floor(lo*Ball.unit)), int(s.ceiling(hi*Ball.unit)))
        fibers += 1
        for yy, zz in product(roots(py(bb), 60), roots(pz(bb), 60)):
            cols = [fn(bb, yy, zz) for fn in tail]
            c, e, f = [dot(cols, col) for col in zip(*phi)]
            assert not (c+e*bb+f*bb*bb).contains0()
            count += 1
assert fibers == 10
print("Additional real b fibers", fibers, "Cartesian boxes", count)


def specialize(w, db, dy):
    """Return grid^db w(t/grid,y), in ascending powers of y."""
    rows = [[] for _ in range(dy+1)]
    for (i, j), c in s.Poly(w, b, y, domain=s.ZZ).terms():
        assert i <= db
        rows[j].append((i, int(c)*grid**(db-i)))
    return lambda t: [sum(c*t**i for i, c in row) for row in rows]


es = specialize(E, 20, 10)
hs = [specialize(h, 28, 18) for h in A]
den = [int(c) for c in divisor.all_coeffs()]


def sample(t):
    f = es(t)
    rows = [fn(t) for fn in hs]
    weights = [a*grid**2+c*t*grid+e*t*t for a, c, e in r["phi"]]
    h = [sum(w*v for w, v in zip(weights, col)) for col in zip(*rows)]
    low = [v.l for v in h]
    delta = sum(v.u-v.l for v in h)
    norm = sum(map(abs, low))
    error = sum(map(abs, f))**18*10*delta*(norm+delta)**9
    assert f[-1] and low[-1]
    u = s.Poly.from_list(f[::-1], y, domain=s.ZZ)
    v = s.Poly.from_list(low[::-1], y, domain=s.ZZ)
    value = int(v.resultant(u))
    scale = sum(c*grid**j*t**(483-j) for j, c in enumerate(den))
    assert scale
    return I(value-error, value+error)/scale


# At most 540+20-483 = 77 after substituting the true cofactors at T=b.
xs = sorted((t for t in range(-40, 41) if t), key=abs)[:78]
coeff = r["interpolate"](xs, [sample(t) for t in xs])
bits = max(max(abs(v.l), abs(v.u)).bit_length() for v in coeff)-600
assert bits > 0
co = [Ball(v.l >> bits, -((-v.u) >> bits)) for v in coeff]
boxes = list(roots(co, 168))
print("Last-site degree-77 cover:", len(boxes), "boxes")

# The terminal row and the third-site determinant with x=V/U.
def evaluate(g):
    f = s.horner(s.horner(s.horner(g, z), y), b)
    assert s.Poly(f, b, y, z).domain == s.ZZ
    return s.lambdify([b, y, z], f, modules="math")


G = [evaluate(g) for g in s.Poly(p["G"].as_expr(), x).all_coeffs()]
py, pz = univariate(E, y), univariate(p["Z"], z)
count = survivors = 0
for bb in boxes:
    aa = 3+2*(bb-1)/(bb*bb-4*bb+2)
    for yy, zz in product(roots(py(bb), 70), roots(pz(bb), 70)):
        count += 1
        cols = [fn(bb, yy, zz) for fn in tail]
        c, e, f = [dot(cols, col) for col in zip(*phi)]
        if not (c+e*bb+f*bb*bb).contains0():
            continue
        survivors += 1
        h = hull([yy, zz, one, aa, bb])
        U, V = dot(m, h), dot(m[1:], h)
        check = sum(fn(bb, yy, zz)*U**j*V**(3-j) for j, fn in enumerate(G))
        assert not check.contains0()
print("Cartesian boxes", count, "third-site exclusions", survivors)
