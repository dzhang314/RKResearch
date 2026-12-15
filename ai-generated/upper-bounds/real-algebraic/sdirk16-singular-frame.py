"""Singular old frames in the grouped SDIRK10 proof. Python 3 + SymPy."""
from math import isqrt
from pathlib import Path
from runpy import run_path

import sympy as s

if not __debug__:
    raise RuntimeError("Assertions are part of this certificate.")

prior = run_path(str(Path(__file__).with_name("sdirk16-old-second.py")))
last = prior["last"]
from witness import Ball
gate, quadratic, sylvester, one, zero = (
    last[k] for k in "gate quadratic sylvester one zero".split())
X, z, mu = prior["X"], prior["z"], prior["mu"]

# The regular singular-frame pairs: old 1,3,5 or 1,2,3.
for y, a, b, k, cubic, scale in (
    (1, 3, 5, z-1, z**3-15*z**2+42*z-10, 8),
    (2, 2, 3, z*(z-2)/4, z**3-12*z**2+34*z-12, 3),
):
    old = (X-1)*(X-a)*(X-b)
    rows = [[-mu(f, y), k*f.subs(X, y)-mu(f, z)] for f in (X**y, old)]
    assert not s.expand(scale*s.Matrix(rows).det()+(z-y)*cubic)
    assert all(cubic.subs(z, t) for t in (1, a, b))
    p, q = [t*one for t in (1, a, b) if t != y]
    for zz in prior["boxes"](s.Poly(cubic, z), 3):
        wy = one/2 if y == 1 else 4*one/3
        wz = -zz**2/2+2*zz-1 if y == 1 else -zz**3/3+2*zz**2-2*zz
        prior["terminal"](y*one, zz, p, q, [wy*zz**j-wz*y**j for j in range(5)])
print("Regular singular frames: both cubics, six z values excluded.")

# The exceptional singular frame has old clocks 1,2,0.
k = z*(z-2)/4
v2, v3 = z*z+4*k-z**3/3, z**3+8*k-z**4/4
assert not s.expand(v3-3*v2+z*(z-2)*(z*z-6*z+4)/4)
assert not s.rem(3*v2+2*z, z*z-6*z+4, z)

r = isqrt(5*Ball.unit*Ball.unit)
for zz in (3+Ball(r, r+1), 3-Ball(r, r+1)):
    v = -2*zz/(3*zz-4)
    e = [one]+[zero]*4
    row = [zz**j+zz*2**j/2 for j in range(5)]
    l = sylvester(quadratic(lambda t: gate(t, row)), quadratic(lambda t: gate(t, e)))
    h = gate(zero, [a+(1-zz/2)*v*b/2 for a, b in zip(row, e)])
    for u, n in ((l, 38), (h, 8)):
        assert not u.contains0() and min(abs(u.lo), abs(u.hi)) > Ball.unit >> n
print("Singular exceptional frame, both z values: terminal resultants > 2^-38 and gates > 2^-8 in absolute value.")
