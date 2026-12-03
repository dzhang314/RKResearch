#!/usr/bin/env python3
"""Intrinsic no-triple-fibre proof for two actual scaled old printed columns."""
import contextlib
from hashlib import sha256
import io
from pathlib import Path
from runpy import run_path

import sympy as S
from flint import fmpq_mpoly_ctx, fmpz_mod_poly_ctx, fq_default_ctx, fq_default_poly_ctx

prev=Path(__file__).resolve().parent.parent/"dirk14-degree-seven-nonzero-sixth-moving-unscaled-order14-cap"
assert sha256((prev/"SHA256SUMS").read_bytes()).hexdigest()==(
   "3e4ffd802d9b3a0afd08e25bfb8ef526a2df40b42c07ff3159c242da99afc1d6")
assert sha256((prev/"replay.py").read_bytes()).hexdigest()==(
   "6789137095eb69f50875706410b02b6c20b0001997684668c4b0a2a6272696f8")
with contextlib.redirect_stdout(io.StringIO()):
    base=run_path(str(prev/"replay.py"))
t,u,a=S.symbols("t u a")
B=S.Poly(S.jacobi(6,1,1,2*a-1),a).primitive()[1].as_expr()
assert B==429*a**6-1287*a**5+1485*a**4-825*a**3+225*a**2-27*a+1
for j in range(6):
    Pj=S.Poly(a*(1-a)*B*a**j,a)
    assert sum(k/(i+1) for (i,),k in Pj.terms())==0
C=35*t**3-60*t**2+30*t-4
U=1575*t**4-3960*t**3+3418*t*t-1108*t+80
V=23*t*t-38*t+16
assert t==base["t"] and C==base["P"]
assert S.cancel(4*V*base["p6"]-3*U*base["pd"])==0
assert S.cancel(2835*C*base["pd"]-2*t**3*(t-1)**3*V)==0
H,jrem=S.div(B.subs(a,1-(1-a)*t),t-1,t)
assert S.expand(jrem-B)==0
N=t**2*(t-1)**2*V
D=C*H
F,R=S.div(U*V.subs(t,u)-V*U.subs(t,u),u-t,u)
assert S.expand(R)==0
G,R=S.div(N*D.subs(t,u)-D*N.subs(t,u),u-t,u)
assert S.expand(R)==0
assert S.degree(F,u)==3 and S.degree(G,u)==7
print("Actual two old print ratios and their undivided differences verified at the six Jacobi scales.")
mpc=fmpq_mpoly_ctx.get(["a","t"],ordering="lex")
ca,ct=mpc.gens()
def cv(f):
    return mpc.from_dict({ij:int(k)for ij,k in S.Poly(f,a,t).terms()})
mod=cv(B)
def pre0(A,B):
  A=list(A)
  l=len(B)-1
  for k in range(len(A)-1,l-1,-1):
     v=A[k]
     A=[(B[-1]*x)%mod for x in A[:-1]]
     for j in range(l):
         A[k-l+j]=(A[k-l+j]-v*B[j])%mod
  return A
f=[cv(x)%mod for x in reversed(S.Poly(F,u).all_coeffs())]
g=[cv(x)%mod for x in reversed(S.Poly(G,u).all_coeffs())]
R=pre0(g,f)
S2=pre0(f,R)
guard=cv(C*V**7)
reduced=[]
for x in S2:
   d,r=divmod(x,guard)
   assert not r
   reduced.append(d)
assert [q.degrees()for q in reduced]==[(5,21),(5,21)]
p=31
assert S.Poly(B,a,modulus=p).is_irreducible
FQ=fq_default_ctx(modulus=fmpz_mod_poly_ctx(p)([int(x)for x in reversed(S.Poly(B,a).all_coeffs())]),var="a")
FP=fq_default_poly_ctx(FQ)
gg=FQ.gen()
def red(P):
    b=[FQ(0) for j in range(P.degrees()[1]+1)]
    for (i,j),v in P.to_dict().items():
       b[j]+=FQ(int(v.numerator)%p)*FQ(1)/FQ(int(v.denominator)%p)*gg**i
    return FP(b)
a0,a1=[red(v)for v in reduced]
assert [a0.degree(),a1.degree()]==[21,21] and a0.gcd(a1)==FP(1)
print("Both exact triple-fibre coefficients have guarded C V^7 factor and no common remaining root in characteristic zero.")
