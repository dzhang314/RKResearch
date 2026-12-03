#!/usr/bin/env python3
"""Two exact moved old banks on which the necessary two-print determinant vanishes."""
import contextlib
from functools import lru_cache
from hashlib import sha256
import io
from math import prod
from pathlib import Path
from runpy import run_path

from flint import fmpq, fmpq_poly
import sympy as S
from sympy.polys.matrices import DomainMatrix

PTH = Path(__file__).resolve().parent.parent / "dirk14-degree-seven-nonzero-sixth-moving-unscaled-order14-cap"
assert sha256((PTH / "SHA256SUMS").read_bytes()).hexdigest() == (
    "3e4ffd802d9b3a0afd08e25bfb8ef526a2df40b42c07ff3159c242da99afc1d6")
assert sha256((PTH / "replay.py").read_bytes()).hexdigest() == (
    "6789137095eb69f50875706410b02b6c20b0001997684668c4b0a2a6272696f8")
with contextlib.redirect_stdout(io.StringIO()):
    base = run_path(str(PTH / "replay.py"))
old, t, c, h, g, A, tap, P, p6, pd, rho, pr = [
    base[k] for k in ("old", "t", "c", "h", "g", "A", "tap", "P", "p6", "pd", "rho", "pr")]
Q = S.Rational
X = S.Symbol("X")
fixed = [Q(1,3), Q(9,10)]
V9 = S.Matrix(list(zip(*old["columns"](c,h,g,d=7))))
quiet = lambda u:S.Matrix([[u**i for i in range(8)]+[0]*4])
V11 = V9.col_join(quiet(fixed[0])).col_join(quiet(fixed[1]))
ker = V11.nullspace()
assert len(ker) == 1
Z = lambda a:S.Poly(a,X)
decode = lambda v:Z(sum(a*(1-X)**j for j,a in enumerate(v[:8])))
K = decode(ker[0])
dproj = K.eval(1-t)
den = S.lcm(S.denom(p6), S.denom(pd))
D = S.expand(den*dproj)
B = Z(X*(X-1)*(X-1+t)*S.prod(X-1+a for a in fixed))
def I(p,j=0):
    return S.Poly(S.expand(sum(a/(i+j+1)for (i,),a in p.terms())),t).as_expr()
U = [[I(B,j+k)for k in range(4)]for j in range(1,6)]
T = []
for z, prn in ((rho,p6),(pr,pd)):
    data = S.Matrix(z+[prn.subs(t,u)for u in fixed])
    v, pars = V11.gauss_jordan_solve(data)
    F = decode(v.subs({u:0 for u in pars}))
    adjusted = S.expand(S.cancel(den*prn)-den*F.eval(1-t))
    # The numerator of the actual decoder of the literal measured print.
    Fnum = Z(D*F.as_expr()+adjusted*K.as_expr())
    assert S.expand(Fnum.eval(1-t)-S.cancel(D*prn)) == 0
    T.append([I(Fnum,j)for j in range(1,6)])
Ddom = S.QQ.poly_ring(t)
det = lambda a:Ddom.to_sympy(DomainMatrix.from_Matrix(S.Matrix(a)).convert_to(Ddom).det())
dm = det(U[:4])
# Schur complement last 2x2 rows are (r0,r1) and (k0,k1).
raw = det([a+[T[0][j],T[1][j]]for j,a in enumerate(U)]+[[0,0,0,1,0,0]])
delta = S.cancel(raw/(D**2 * dm))
assert delta.subs(t,Q(1,8)) == Q(156191335388,1286645026827873825)
num, den2 = S.fraction(delta)
pol = S.Poly(num,t,domain=S.QQ).monic()
assert pol.degree()==6 and pol.is_irreducible
assert S.degree(den2,t)==7
sep = S.prod(t-a for a in c+fixed)
guards = [dproj,dm,den2,P,sep]
for a in guards:
    assert S.gcd(pol,S.Poly(a,t,domain=S.QQ)).degree()==0
assert len(pol.intervals())==2 and pol.count_roots(0,1)==2
boxes = [(Q(".461546296175397"),Q(".461546296175398")),
         (Q(".868129823783331"),Q(".868129823783333"))]
for a,b in boxes:
    assert pol.count_roots(a,b)==1 and pol.eval(a)*pol.eval(b)<0
    assert all(not a<=u<=b for u in c+fixed)
print("Two isolated real roots of a common irreducible sextic, with live old square, low and moment pivots.")

def fp(z):
    q = S.Poly(z,t,domain=S.QQ)
    return fmpq_poly([fmpq(int(a.p),int(a.q))for a in reversed(q.all_coeffs())])
f = fp(pol.as_expr())
one = fp(1)
def ev(z):
    x,y=S.fraction(S.cancel(z))
    d,e,_=fp(y).xgcd(f)
    assert d == one
    return (fp(x)*e)%f
cs = [ev(u) for u in c+[t]+fixed]
rows = [[ev(x) for x in a] for a in A]
for u in [t]+fixed:
    a=[ev(x.subs(t,u))for x in tap]
    rows.append(a[:-1]+[ev(0)]*(len(rows)-9)+a[-1:])
assert all(len(a)==i+1 for i,a in enumerate(rows)) and len(rows)==12
assert all(sum(row)%f==x for row,x in zip(rows,cs))
@lru_cache(None)
def powers(n):
    return [(x**n)%f for x in cs]
def act(v):
    return tuple(sum(a*b for a,b in zip(row,v))%f for row in rows)
@lru_cache(None)
def phi(tree):
    if not tree:return (one,)*12
    return tuple(prod(a,start=one)%f for a in zip(*(act(phi(v))for v in tree)))
measure = (0,7,9,10,11)
count = 0
for k in range(1,9):
    for tr in old["trees"](k):
        expect = [x*ev(Q(k,old["den"](tr)))%f for x in powers(k-1)]
        z = phi(tr)
        assert all(z[i]==expect[i] for i in (measure if k<=7 else measure[:2]))
        count += 1
assert count==200
H=[(a-x*ev(Q(1,3)))%f for a,x in zip(act(powers(2)),powers(3))]
Ad=act([(a*x)%f for a,x in zip(H,powers(3))])
R=[(a-x*ev(Q(1,7)))%f for a,x in zip(act(powers(6)),powers(7))]
for i,u in zip(measure[2:],[t]+fixed):
    assert Ad[i]==ev(pd.subs(t,u)) and R[i]==ev(p6.subs(t,u))
assert (R[9]*Ad[10]-R[10]*Ad[9])%f != 0
assert (fp(num)%f).is_zero()
print("Both embeddings have twelve actual causal old rows, 200 checked profiles, and independent original printed columns.")
print("The exact two-print old compatibility determinant is zero; no late scalar or reverse attachment is asserted.")
