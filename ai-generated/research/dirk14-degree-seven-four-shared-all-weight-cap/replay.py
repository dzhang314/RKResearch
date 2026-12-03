#!/usr/bin/env python3
"""Exact cardinal, causal retap, and old guards for four shared proper clocks."""
import contextlib
from hashlib import sha256
import io
from pathlib import Path
from runpy import run_path

import sympy as S

here = Path(__file__).resolve().parent.parent
pins = (
    ("four", "229a109d2e17755103b35d7daa037b60e02382a9601e8cc4479dd602f623365d",
     "08b98baf31cd4fb915f41537fae897eb7932e0d5c93fee8bdab8565e5703cd1b"),
    ("five", "20b66ad23523820c22ec01c8c3f699fadb31e5e5f9e51c71898da7d4bca0d8e1",
     "af339ae8bfc23fca2f3ed8107993e2f44966a66929e17b248953cb3b9f5dfbd5"),
)
out = {}
for tag, manifest, replay in pins:
    folder = here / f"dirk14-degree-seven-vertical-retap-{tag}-proper-cap"
    path = folder / "replay.py"
    assert sha256((folder / "SHA256SUMS").read_bytes()).hexdigest() == manifest
    assert sha256(path.read_bytes()).hexdigest() == replay
    with contextlib.redirect_stdout(io.StringIO()):
        out[tag] = run_path(str(path))

x, s, t, q, r, e = S.symbols("x s t q r e")
H = S.prod(x-j for j in (0, 1, -3, 2, 3, 5, 11, 17))
def card(z):
    return S.div(H, x-z, x)[0]
for u in (0, 1, 2, 5, 17):
    for v in (0, 1, 2, 5, 17):
        if u == v:
            continue
        diff = S.Poly(card(u)-card(v), x)
        assert diff.degree() == 6
        assert all(diff.eval(j) == H.diff(x).subs(x,j)*((u==j)-(v==j))
                   for j in (0, 1, -3, 2, 3, 5, 11, 17))
        assert S.cancel(diff.eval(q)-H.subs(x,q)*(1/(q-u)-1/(q-v))) == 0
        assert S.Poly(diff.as_expr() * x**7, x).degree() == 13
print("Eight-label cardinal differences use exactly the degree-thirteen scalar budget.")

# Rank-one omitted physical donors, some with a zero input weight; the
# chosen clocks need not agree or have the same sign. An explicit sparse
# example permits a later removed column because the common line is zero
# on all of its earlier recipients. Affine retapping uses 0 and s only.
nodes = [S.Rational(j) for j in (0, 2, -3, 1, -11, 5, 7)]
weights = list(map(S.Rational, (0, 2, -3, 0, 7, -5, 1)))
kept, erased = (1, 4, 6), (0, 2, 3, 5)
M = S.zeros(7, 7)
v = S.Matrix([0, 0, -13])
gamma = [7, -3, 2, 11]
for i, j in enumerate(kept):
    for k, a in zip(erased, gamma):
        M[j, k] = v[i] * a
assert all(M[i,j] == 0 for i in range(7) for j in range(i+1,7))
L = lambda p: sum(a*weights[j]*p(nodes[j]) for a,j in zip(gamma,erased))
c = nodes[kept[0]]
for m in range(5):
    p = lambda x0: x0**m
    aff = lambda y: (1-y/c)*p(S.S.Zero)+(y/c)*p(c)
    delta = S.Matrix([(sum(M[i,j]*weights[j]*p(nodes[j]) for j in erased)
             -v[k]*L(aff))/weights[i] for k,i in enumerate(kept)])
    assert delta == S.Matrix([a/weights[i] for a,i in zip(v,kept)])*(L(p)-L(aff))
    if m <= 1:
        assert delta.is_zero_matrix

P = x*(x-1)*(x-r)
Jr = lambda f: S.integrate(f,(x,0,r))
cubic = S.factor(Jr(P)+e*(S.Rational(1,2)-r))
assert cubic.subs(r,S.Rational(1,2)) == S.Rational(1,64)
quartic = S.factor(Jr(x*P)+e*(S.Rational(9,5)-(1+r)*S.Rational(3,2)+r))
assert S.cancel(quartic.subs(e,r**3*(2-r)/(6*(2*r-1)))
                + r**3*(r-1)**3/(10*(2*r-1))) == 0
print("Literal rank-one donor omission and both nonpolar and polar scalar retap failures.")

B = S.prod(x-j for j in (-1, 1, 2, 3, 5))
assert S.Poly(x*B**2*(x-q)**2, x).degree() == 13
P6 = S.prod(x-j for j in (2, 3, 5, 7, 11, 13))
assert S.Poly(P6**2, x).degree() == 12
assert all(S.Poly(L*P6**2, x).degree() == 13 for L in (x, 1-x))
J6 = S.Poly(S.jacobi(6,1,1,2*x-1),x,domain=S.QQ).monic()
assert J6.count_roots(0,1) == 6 and J6.gcd(J6.diff()).degree() == 0
assert all(S.integrate(x*(1-x)*J6.as_expr()*x**j,(x,0,1)) == 0 for j in range(6))
for z in (S.Rational(2,5), S.Rational(6,7)):
    assert 1-1/z < 0 and J6.eval(1-1/z) != 0
assert [out["four"]["J"].degree(),out["four"]["M"].rank()] == [6,7]
print("Signed scalar positivity leaves Lobatto support; both actual old Jacobi pivots are excluded.")
