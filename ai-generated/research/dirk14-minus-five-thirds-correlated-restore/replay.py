"""Exact four-evaluation decoder conversion at old ratio -5/3."""
import json
from pathlib import Path

import sympy as s

HERE = Path(__file__).resolve().parent
r = -s.Rational(5, 3)
x = s.Symbol("x")
doc = json.loads((HERE.parent/"dirk13-two-free-copy-eight-bank/generic-eight.json").read_text())


def ev(term):
    ps, qs = term
    def a(coeff):
        return sum(s.Rational(v)*r**j for j,v in enumerate(coeff))
    return a(ps)/a(qs)


A = s.Matrix([[ev(v) for v in row] for row in doc["A"]])
D = s.Matrix([[ev(v) for v in row] for row in doc["D"]])
c = [ev(v) for v in doc["c"]]
inds = (0, 5, 6, 7)
B = s.prod(x-c[i] for i in (0,5,7))
F = s.expand(B**2)
sig = s.diff(F, x)
delta = (A[6,:] - s.Matrix([[c[6]**(j+1)/(j+1) for j in range(6)]])*D).dot(
    s.Matrix([z**5 for z in c])
)
assert delta == s.Rational(71,264)
assert F.subs(x,c[6]) == s.Rational(16,9)
alpha = delta/F.subs(x,c[6])
assert alpha == s.Rational(213,1408)
assert all(sig.subs(x,c[i]) == 0 for i in inds)
v = s.Matrix([sig.coeff(x,j) for j in range(6)])
norm = 1+alpha*v[5]
assert norm == s.Rational(1343,704)
D1 = D + alpha*v*D[5,:]
for i in inds:
    z = c[i]
    assert s.Matrix([[z**j for j in range(6)]])*D1 == s.eye(8)[i,:]
    assert s.Matrix([[z**(j+1)/(j+1) for j in range(6)]])*D1 == A[i,:]
assert D1*s.Matrix([u**5 for u in c]) != s.eye(6)[:,5]
h = A*s.Matrix([u*u for u in c])-s.Matrix([u**3/3 for u in c])
pair = s.Matrix.hstack(D1*s.Matrix([u**2*y for u,y in zip(c,h)]),
                      D1*s.Matrix([u**3*y for u,y in zip(c,h)]))
assert pair.rank() == 2
print("Exact four literal evaluations and four integrated rows for D′, on all eight inputs.")
print("Correlated coefficient", alpha, "degree-five transform pivot", norm)
print("D′ is not a P5 reproducer; its actual old dirty B4P1 rank stays two.")
