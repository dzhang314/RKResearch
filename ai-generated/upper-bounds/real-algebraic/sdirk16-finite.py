"""Finiteness of clock choices for grouped SDIRK10. Python 3 + SymPy."""
from itertools import product
from math import isqrt
from pathlib import Path
from runpy import run_path

import sympy as s

if not __debug__:
    raise RuntimeError("Assertions are part of this certificate.")

prior = run_path(str(Path(__file__).with_name("sdirk16-old-second.py")))
from witness import Ball, dot, hull, pmul, shift
X, a, b, y, z, one, zero, m, det, mu, num, gate, quadratic, boxes, terminal_roots = (
    prior[key] for key in
    "X a b y z one zero m det mu num gate quadratic boxes terminal_roots".split())


class Rect:
    """One complex conjugate pair is needed in the exceptional specialization."""
    def __init__(self, x, y=zero):
        self.x, self.y = x, y

    def __add__(self, v):
        if isinstance(v, Rect):
            return Rect(self.x+v.x, self.y+v.y)
        return Rect(self.x+v, self.y)

    __radd__ = __add__

    def __neg__(self):
        return Rect(-self.x, -self.y)

    def __sub__(self, v):
        return self+-v

    def __rsub__(self, v):
        return -self+v

    def __mul__(self, v):
        if isinstance(v, Rect):
            return Rect(self.x*v.x-self.y*v.y, self.x*v.y+self.y*v.x)
        return Rect(self.x*v, self.y*v)

    __rmul__ = __mul__

    def __pow__(self, n):
        assert n >= 0
        return self*self**(n-1) if n else Rect(one)

    def __truediv__(self, v):
        if isinstance(v, Rect):
            return self*Rect(v.x, -v.y)/(v.x*v.x+v.y*v.y)
        return Rect(self.x/v, self.y/v)


def value(p, x):
    v = x*0
    scale, q = p.clear_denoms(convert=True)
    for c in q.all_coeffs():
        v = v*x+int(c)
    return v/int(scale)


def nonzero(v):
    parts = (v.x, v.y) if isinstance(v, Rect) else (v,)
    assert any(not w.contains0() and min(abs(w.lo), abs(w.hi)) >= Ball.unit >> 20
               for w in parts)


# Evaluate F on each unit last row once. This also works with complex y,z.
phi = [quadratic(lambda T: gate(T, [one if j == i else zero for j in range(5)]))
       for i in range(5)]


def terminal(aa, bb, yy, zz, tail):
    c, d, e = [dot(tail, col) for col in zip(*phi)]
    for t in (one, aa, bb):
        nonzero(c+d*t+e*t*t)
    L = hull([yy, zz, one, aa, bb])
    u, v = dot(L, m), dot(L, m[1:])
    nonzero(c*u*u+d*u*v+e*v*v)


def exceptional(bb, yy, zz):
    aa = 3+2*(bb-1)/(bb*bb-4*bb+2)
    H = hull([yy, bb])
    J = [yy*0]+H
    points = (yy*0+bb, yy, zz)
    rows = [[-shift(H, t), -shift(J, t)] for t in points]
    tail = [det([r+[t**i] for r, t in zip(rows, points)]) for i in range(5)]
    terminal(aa, bb, yy, zz, tail)


# Regular curve C(a,y)=R(a,y,z)=0, with a=4 for the nonidentity check.
D = a**3-7*a*a+10*a-2
bad = 4*a**3-24*a*a+39*a-17
B, T = 2*a-1, -2*(a-1)*(3*a-5)/D
Q = X**2-2*(a-1)*(2*a-3)*X/(a-2)**2+2*(a-1)**2/((a-3)*(a-2))
C = num(mu(Q, y))
g = (s.Rational(1, 2), 2*a-1-a*a/2, 2*B-1-B*B/2+T*(a-1))
Lg = (g[0], g[1]+(a-1)/2, g[2]+(B-1-T)/2+T*g[1])
row = [prior["correctability"]((1, a, B), g, Lg, y, j, lambda r: s.Matrix(r).det())
       for j in range(3)]
cols = [(X-y)*X**j for j in range(3)]
raw = num(s.Matrix([[mu(u, w) for u in cols] for w in (y, z)]+[row]).det())
R = s.exquo(raw, y**2*(y-z)*(a-1)**3, y, a, z)
assert s.degree(C, y) == s.degree(R, z) == 3
assert s.groebner([C]+s.Poly(R, z).all_coeffs(), y, a, domain=s.QQ).contains(
    (a-1)**2*bad)
cy, rz = C.subs(a, 4), R.subs(a, 4)
prior["coprime"](cy, s.Poly(rz, z).LC())
pz = s.Poly(s.resultant(cy, rz, y), z)
assert s.degree(cy, y) == 3 and pz.degree() == 9
for yy, zz in product(boxes(s.Poly(cy, y), 3), boxes(pz, 9)):
    c, d = [value(s.Poly(u.subs(a, 4), y), yy) for u in row[:2]]
    K = pmul([-yy, one], [d, -c])
    wy, wz = -shift(K, yy), -shift(K, zz)
    terminal(4*one, 7*one, yy, zz, [wy*zz**j-wz*yy**j for j in range(5)])
print("Regular: no free z; all four eliminants nonzero at a=4.")

# Exceptional curve, with paired first-two-row elimination as checked previously.
guard = b*b*(y-b)**3*(z-b)*(y-z)
F = [s.exquo(r, guard*prior["d1"], b, y, z) for r in prior["Rs"][:2]]
E = s.exquo(s.resultant(*F, z), y**4*(y-b)**4, b, y)
L = s.subresultants(*F, z)[-2]
assert s.degree(L, z) == 1 and s.degree(E, y) == 10
u = s.gcd_list(s.Poly(E, y).all_coeffs())
assert u.is_number and u != 0
# If both F's vanish as polynomials in z, use the remaining terminal condition.
r0, d3 = b**3-6*b**2+12*b-4, b**3-9*b**2+18*b-6
coeff = [c for f in F for c in s.Poly(f, z).all_coeffs()]
for extra, target in (([], b**2*d3*r0**2), ([r0], y), ([d3], prior["d1"])):
    assert s.groebner(coeff+extra, y, b, domain=s.QQ).contains(target)
for bb in boxes(s.Poly(d3, b), 3):
    yylist = list(terminal_roots([bb, -bb-3, one]))
    assert len(yylist) == 2
    for yy in yylist:
        exceptional(bb, yy, -one)
print("Exceptional vertical fibers: six pairs; four nonzero tests at z=-1.")

# At b=-1, eight real roots and one conjugate pair exhaust all ten roots.
p = s.Poly(E.subs(b, -1), y, domain=s.QQ).clear_denoms(convert=True)[1]
c, d = [s.Poly(t, y) for t in s.Poly(L.subs(b, -1), z).all_coeffs()]
assert p.degree() == 10
prior["coprime"](p.as_expr(), c.as_expr())
roots = boxes(p, 8)
p0, p1, p2 = [int(t) for t in p.all_coeffs()[:3]]
s1 = -p1/(p0*one)-sum(roots)
s2 = (p1/(p0*one))**2-2*p2/(p0*one)-sum(t*t for t in roots)
q = s1*s1/4-s2/2
assert q.lo > 0
roots.append(Rect(s1/2, Ball(isqrt(q.lo*Ball.unit), isqrt(q.hi*Ball.unit)+1)))
for yy in roots:
    exceptional(-one, yy, -value(d, yy)/value(c, yy))
print("Exceptional: all four eliminants nonzero at b=-1 including conjugate pair.")
