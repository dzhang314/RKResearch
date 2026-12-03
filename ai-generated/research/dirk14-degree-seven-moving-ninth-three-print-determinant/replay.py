#!/usr/bin/env python3
"""Universal original-first-eight determinant after actual ninth tap cancellation."""
from pathlib import Path
from runpy import run_path
from sympy import Matrix, symbols, Rational as Q, cancel, integrate
from hashlib import sha256
import contextlib,io
old=Path(__file__).resolve().parent.parent/"dirk14-degree-seven-half-trapezoid-old"/"replay.py"
assert sha256((old.parent/"SHA256SUMS").read_bytes()).hexdigest()==(
    "dd16c665a825f6554c46d432f0f6b9e9b2fdedead0cb5fc0d58447b46dd37e3b")
assert sha256(old.read_bytes()).hexdigest()==(
    "3aa73a7af444201adb1c3720134ba4af8f7b8825007df71e29804f6d15b7cd5f")
with contextlib.redirect_stdout(io.StringIO()):
    m=run_path(str(old))
    _,c,h,g=m['first_eight']()
F=[[x**j for j in range(7)]+[x**j*a for j in range(4)]+[b]
   for x,a,b in zip(c,h,g,strict=True)]
B=Matrix(F)
assert B.rank()==8
ns=B.nullspace()
x,u,v=symbols("x u v")
P=[sum(q*x**j for j,q in enumerate(row[:7]))for row in ns]
assert all(p.subs(x,0)==p.subs(x,1)==0 for p in P)
assert Matrix([list(row[:7])for row in ns]).rank()==4
scale=x*(x-1)
shown=[
 -(3675*x**4-7175*x**3+4590*x*x-1150*x+108)/1773,
 -(13965*x**4-28644*x**3+19806*x*x-5552*x+568)/4137,
 -2*(838635*x**4-1772477*x**3+1277928*x*x-377872*x+40248)/434385,
 8*(14700*x**4-32837*x**3+26043*x*x-8737*x+1023)/12411,
]
assert all(cancel(p-scale*q)==0 for p,q in zip(P,shown,strict=True))
J=[integrate(p,(x,0,x))for p in P]
def E(q,fs):return Matrix([p.subs(x,q)for p in fs])
Z=Matrix.hstack(E(u,P),E(v,P),E(u,J),E(v,J))
assert cancel(Z.det(method="domain-ge")+
              Q(8,7037037)*u**4*v**4*(u-1)**4*(u-v)**4*(v-1)**4)==0
print("The four genuine scalar null polynomials and undivided evaluation/primitive determinant agree exactly.")
