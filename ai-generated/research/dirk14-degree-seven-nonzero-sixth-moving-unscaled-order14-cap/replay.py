#!/usr/bin/env python3
"""Original low causal system and nonzero first pure A(c^3 h) print."""
import contextlib
from hashlib import sha256
import io
from pathlib import Path
from runpy import run_path

import sympy as S

OLD = Path(__file__).resolve().parent.parent / "dirk14-degree-seven-half-trapezoid-old"
assert sha256((OLD / "SHA256SUMS").read_bytes()).hexdigest() == (
    "dd16c665a825f6554c46d432f0f6b9e9b2fdedead0cb5fc0d58447b46dd37e3b")
assert sha256((OLD / "replay.py").read_bytes()).hexdigest() == (
    "3aa73a7af444201adb1c3720134ba4af8f7b8825007df71e29804f6d15b7cd5f")
with contextlib.redirect_stdout(io.StringIO()):
    old = run_path(str(OLD / "replay.py"))
    tab = old["nine_and_copies"]()
Q = S.Rational
t = old["t"]
c, h, g, A = [[*tab[k][:9]] for k in ("c", "h", "g", "rows")]
F = [[x**j*a for x,a in zip(c,h)] for j in range(3)]+[g]
pad = [[x**j*a for x,a in zip(c,h)] for j in range(3,6)]
assert S.Matrix(F+pad).rank() == 7
old_action = lambda u: old["act"](A,u)
d = pad[0]
pr = old_action(d)
rho = [a-x**7/7 for a,x in zip(old_action([x**6 for x in c]),c)]
assert c[0] == 0 and c[7] == 1 and pr[0] == pr[7] == rho[0] == rho[7] == 0
assert all(old_action(u)[i] == 0 for i in (0,7) for u in F)
assert all(old_action([x**j for x in c])[i] == c[i]**(j+1)/(j+1)
           for i in (0,7) for j in range(6))
print("Original nine rows have both zero eighth endpoints and independent measured-kernel padded directions.")

donors = S.Matrix(list(zip(*old["columns"](c,h,g))))
kernel = donors.nullspace()
assert len(kernel) == 1
p = S.Poly(sum(a*t**j for j,a in enumerate(kernel[0][:6])), t)
P = 35*t**3-60*t**2+30*t-4
assert p == S.Poly(t*(t-1)*P/105,t)
J = p.integrate()
assert J == S.Poly(t**2*(t-1)**2*(5*t-2)*(7*t-6)/630,t)
assert S.gcd(p,J) == S.Poly(t*(t-1),t,domain=S.QQ)
M = donors.T.row_join(S.Matrix(old["col_values"](t,0,0)))
rhs = S.Matrix(old["target"](t,0,0))
tap = [S.cancel(u) for u in M.inv()*rhs]
assert all(S.cancel(a-b)==0 for a,b in zip(M*S.Matrix(tap),rhs))
assert S.cancel(tap[-1]-J.as_expr()/p.as_expr()) == 0
assert all(S.rem(t*(t-1)*P,S.denom(a),t)==0 for a in tap)
print("The true first clean row has a live low-feature pivot at every admissible real nonendpoint clock.")

pd = S.cancel(sum(a*u for a,u in zip(tap,d+[0])))
p6 = S.cancel(sum(a*x**6 for a,x in zip(tap,c+[t]))-t**7/7)
psi = 23*t*t-38*t+16
assert S.expand(23*psi-(23*t-19)**2) == 7
assert S.cancel(pd - 2*t**3*(t-1)**3*psi/(2835*P)) == 0
assert S.cancel(p6 - t**3*(t-1)**3*(1575*t**4-3960*t**3+3418*t*t-1108*t+80)/
                (1890*P)) == 0
print("Its original A(c^3 h) print is nonzero at every regular real proper clock.")
