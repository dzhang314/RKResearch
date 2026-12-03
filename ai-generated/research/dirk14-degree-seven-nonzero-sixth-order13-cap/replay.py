#!/usr/bin/env python3
"""Exact old-bank constants for the two-print order-thirteen cap."""
import contextlib
from hashlib import sha256
import io
from pathlib import Path
from runpy import run_path

import sympy as S

old_path = Path(__file__).resolve().parent.parent / "dirk14-degree-seven-half-trapezoid-old"
assert sha256((old_path / "SHA256SUMS").read_bytes()).hexdigest() == (
    "dd16c665a825f6554c46d432f0f6b9e9b2fdedead0cb5fc0d58447b46dd37e3b")
assert sha256((old_path / "replay.py").read_bytes()).hexdigest() == (
    "3aa73a7af444201adb1c3720134ba4af8f7b8825007df71e29804f6d15b7cd5f")
with contextlib.redirect_stdout(io.StringIO()):
    old = run_path(str(old_path / "replay.py"))
    tbl = old["nine_and_copies"]()
Q = S.Rational
X, s = S.symbols("X s")
c, h, g, A, pure = [tbl[k] for k in ("c", "h", "g", "rows", "pure")]
act = lambda u: old["act"](A, u)
power = lambda j: [x**j for x in c]
mark = lambda j: [x**j * t for x, t in zip(c, h)]
cols = [power(j) for j in range(8)] + [mark(j) for j in range(3)] + [g]
D = S.Matrix(list(zip(*cols))).inv()[:8, :]
p = lambda f: S.Poly(f, X)
deduce = lambda u: p(sum(a * (1-X)**j for j, a in enumerate(D * S.Matrix(u))))
B = p(S.prod(X-1+c[i] for i in pure))
assert B == p(X*(X-1)*(X-Q(7,8))*(X-Q(2,3))*(X-Q(1,10)))
assert [c[i] for i in pure] == [0,1,Q(1,8),Q(1,3),Q(9,10)]
assert [a-b/3 for a,b in zip(act(power(2)),power(3))] == h
for i in pure:
    assert list((S.Matrix([[c[i]**j for j in range(8)]]) * D)[0, :]) == [
        int(i == j) for j in range(12)]
    assert all(act(cols[j])[i] == 0 for j in range(8,12))
    assert all(act(power(j))[i] == c[i]**(j+1)/(j+1) for j in range(6))
mr = [deduce(mark(j)).div(B) for j in range(3,6)]
assert all(r.is_zero for _,r in mr)
rank_det = S.Matrix([[t.nth(j) for j in range(3)] for t,_ in mr]).det()
assert rank_det == Q(33554432, 299404908495)
print("Actual reflected P7+F6 decoder, five measured copies, and BP2 rank cleared.")

rho = [v-x/7 for v,x in zip(act(power(6)),power(7))]
T = [deduce(rho),deduce(act(mark(3)))]
assert S.Matrix([[rho[i],act(mark(3))[i]] for i in pure[2:4]]).det() == Q(
    -18253697,6785291755192320)
def intp(f, j=0):
    return sum(a/(i+j+1) for (i,),a in p(f).terms())
M = S.Matrix([[intp(B,j+k) for k in range(4)] for j in range(1,5)])
assert M.det() == Q(-8700469,2315093511380454604800000000)
V = M.inv()
from_vec = lambda v: p(sum(a*X**j for j,a in enumerate(v)))
base = [from_vec(-V*S.Matrix([intp(t,j) for j in range(1,5)])) for t in T]
H = p(X**4) - from_vec(V*S.Matrix([intp(B,j+4) for j in range(1,5)]))
v = from_vec(V*S.Matrix([0,0,0,1]))
assert [intp(B*H,j) for j in range(1,5)] == [0]*4
assert [intp(B*v,j) for j in range(1,5)] == [0,0,0,1]
for a,t in zip(base,T):
    assert [intp(B*a+t,j) for j in range(1,5)] == [0]*4
k = [a.nth(3) for a in base]
r = [intp(B*a+t,5) for a,t in zip(base,T)]
assert k == [Q(621834032849744,30256202864853), Q(-337550231779904,90768608594559)]
assert r == [Q(328383666852947,981281273794058437200), Q(-222323488826,3345277069752471945)]
Delta = r[0]*k[1]-r[1]*k[0]
assert Delta == Q(156191335388,1286645026827873825)
print("Actual printed moment matrix is invertible and the constant-marker compatibility determinant is nonzero.")

# Direct exact polynomial audit of the affine identity, with no approximation/inversion in s.
Sp = [p((X-s)*a.as_expr())-kap*H-err*v for a,kap,err in zip(base,k,r)]
for a,t in zip(Sp,T):
    assert a.degree() <= 3
    assert all(S.expand(intp(B*a+p((X-s)*t.as_expr()),j)) == 0 for j in range(1,5))
ev = lambda a: a.as_expr().subs(X,s)
q, rem = S.div(H.as_expr()*ev(v)-v.as_expr()*ev(H), X-s, X)
assert S.expand(rem) == 0
assert S.expand(intp(B*p(q),1)) == 1
mix = p(ev(Sp[1])*Sp[0].as_expr()-ev(Sp[0])*Sp[1].as_expr())
F, rem = S.div(X*B.as_expr()*mix.as_expr(),X-s,X)
assert S.expand(rem) == 0
value = intp(p(F) + p(X*(ev(Sp[1])*T[0].as_expr()-ev(Sp[0])*T[1].as_expr())))
assert S.expand(value) == -Delta
print("The undivided affine-marker combination has the same strict nonzero defect, with no excluded real slope.")
