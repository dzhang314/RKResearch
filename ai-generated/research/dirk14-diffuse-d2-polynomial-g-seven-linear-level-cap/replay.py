#!/usr/bin/env python3
from contextlib import redirect_stdout
from hashlib import sha256
from io import StringIO
from pathlib import Path
import runpy
import sympy as S
from flint import ctx
R=Path(__file__).resolve().parents[1]
P=R/"dirk14-diffuse-d2-polynomial-g-seven-rank-three-six"
a=P/"SHA256SUMS"
assert sha256(a.read_bytes()).hexdigest()=="db3a38f3363758745a98b4c453022c9efc4b07dd8b046104f24c38a82bcdda82"
for l in a.read_text().splitlines():
    h,n=l.split(maxsplit=1);assert sha256((P/n).read_bytes()).hexdigest()==h
with redirect_stdout(StringIO()) as o:
    U=runpy.run_path(str(P/"replay.py"))
assert o.getvalue()==(P/"expected.txt").read_text()
ctx.dps=225
B,x6,T=(U[v]for v in ("B","x6","tail"))
w=1-x6
assert B(".95990")<w<B(".95993")
assert 0 not in T(w)
assert all(abs(w-x)>B(".009")for x in [*U["ys"][1:],U["anchor"]])
x,g,k=S.symbols("x g k")
m=(715*x**6-2145*x**5+2431*x**4-1287*x**3+319*x*x-33*x+1)/715
h=8125*x**4-16250*x**3+10075*x*x-1950*x+63
assert S.expand(h-h.subs(x,1-x))==0
assert S.expand(m-m.subs(x,S.Rational(1,5))-
                (x-S.Rational(1,5))*(x-S.Rational(4,5))*h/8125)==0
assert S.expand(g*x/2-k*x*x/2-x*(g-k*x)/2)==0
assert S.expand(g*(x*x/3+k)-k*(x**3/3+g)-x*x*(g-k*x)/3)==0
print("Exact factor and both undivided original self conditions force the same co-level contact.")
print("The sole remaining proper co-level root is strictly absent from the true scalar tail of the verified six.")
