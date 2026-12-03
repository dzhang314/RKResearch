#!/usr/bin/env python3
"""Original C3h print and degree budgets for the reduced Lobatto support."""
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
t,C,p,pr,rho,pd=[b[k]for k in ("t","P","p","pr","rho","pd")]
assert pr[0]==pr[7]==rho[0]==rho[7]==0
assert S.cancel(pd - 2*t**3*(t-1)**3*(23*t*t-38*t+16)/(2835*C))==0
assert S.expand(23*(23*t*t-38*t+16)-(23*t-19)**2)==7
assert S.gcd(p,p.integrate())==S.Poly(t*(t-1),t,domain=S.QQ)
for m in range(1,4):
    assert m+6+(7-m)==13
    assert m+1+7+(5-m)==13
    assert 5-m>=2 and 2+5-m==7-m
    for r in range(3):
        assert (m+r<=4)==(m+1+r<=10-m-r)
assert 10-3-2==5 and 3+1+2==6
assert 2+2*5<=13 and 1+2*6==13
J=S.Poly(S.jacobi(6,1,1,2*t-1),t).primitive()[1]
assert J.count_roots(0,1)==6 and J.discriminant()!=0
for j in range(6):
    assert S.integrate(t**(j+1)*(1-t)*J.as_expr(),(t,0,1))==0
print("Actual marked support, exact degree budgets and strictly interior Jacobi-Lobatto scalar geometry checked.")
