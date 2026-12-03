#!/usr/bin/env python3
"""Exact old-only Jacobi test for the rank-two four-proper continuation."""
import contextlib
from hashlib import sha256
import io
from pathlib import Path
from runpy import run_path

import sympy as S

old_path=Path(__file__).resolve().parent.parent/"dirk14-degree-seven-nonzero-sixth-moving-unscaled-order14-cap"
assert sha256((old_path/"SHA256SUMS").read_bytes()).hexdigest()==(
    "3e4ffd802d9b3a0afd08e25bfb8ef526a2df40b42c07ff3159c242da99afc1d6")
assert sha256((old_path/"replay.py").read_bytes()).hexdigest()==(
    "6789137095eb69f50875706410b02b6c20b0001997684668c4b0a2a6272696f8")
with contextlib.redirect_stdout(io.StringIO()):
    b=run_path(str(old_path/"replay.py"))
t,P,p6,pd,c,F,pad,rho,pr=[b[k]for k in ("t","P","p6","pd","c","F","pad","rho","pr")]
Q=S.Rational
M=S.Matrix(F+pad[:2]+[rho])
q,p=M.T.gauss_jordan_solve(S.Matrix(pr))
assert not p and M.rank()==7 and q[-1]==Q(-14,69)
assert S.cancel(pd+Q(14,69)*p6-
    t**3*(t-1)**3*(5*t-2)**2*(7*t-6)**2/(7245*P))==0
ell,fs=M.gauss_jordan_solve(S.Matrix([0]*6+[1]))
ell=ell.subs({rr:0 for rr in fs})
assert M*ell==S.Matrix([0]*6+[1])
a=S.Symbol("a")
J=S.Poly(S.jacobi(6,1,1,2*a-1),a,domain=S.QQ).primitive()[1]
def j_at(x):
    return J.as_expr().subs(a,1-(1-a)*x)
P0=sum(k*x*j_at(x)for k,x in zip(ell,c))
for u in (Q(2,5),Q(6,7)):
    assert P.subs(t,u)!=0
    r=S.cancel(p6.subs(t,u))
    assert r!=0 and pd.subs(t,u)==-Q(14,69)*r
    lift=S.Poly(r*P0-u*j_at(u),a,domain=S.QQ)
    assert lift.rem(J).degree()==5 and lift.gcd(J).degree()==0
print("The actual rank-exception first clocks are exactly 2/5 and 6/7.")
print("Both genuine original matching equations at those repeats are coprime to the shifted Jacobi polynomial.")
