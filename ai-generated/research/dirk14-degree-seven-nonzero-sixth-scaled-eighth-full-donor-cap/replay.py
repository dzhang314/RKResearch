#!/usr/bin/env python3
"""Full-donor degree-five unit test with fixed first appended clean clock 1/8."""
import contextlib
from hashlib import sha256
import io
from pathlib import Path
from runpy import run_path

import sympy as S

pp=Path(__file__).resolve().parent.parent/"dirk14-degree-seven-nonzero-sixth-scaled-real-clean-bank"
assert sha256((pp/"SHA256SUMS").read_bytes()).hexdigest()==(
    "86c02ea0753c65ca29c516ce1499a4f866065ff91263fab6fd1728837184629c")
assert sha256((pp/"replay.py").read_bytes()).hexdigest()==(
    "fc77bccf85017025bf43f557b3f591486273f5454e8e56e1d8b9ef2cbd801152")
with contextlib.redirect_stdout(io.StringIO()):
    d=run_path(str(pp/"replay.py"))
Qbasis_keys=("pl","t","u","a","Q","X0","F","K","J","det2","num","m","pd","p6")
globals().update({k:d[k] for k in Qbasis_keys})
assert X0==Q(1,8)
assert S.gcd(S.Poly(K.subs(t,X0),a),S.Poly(J,a)).degree()==0
assert all(f.subs(t,X0)!=0 for f in F)
assert (pd/p6).subs(t,X0)==Q(-190208,152907)
donor = m["F"]+m["pad"][:2]+[m["rho"]]
old = S.Matrix(donor).T
sol,pars=old.gauss_jordan_solve(S.Matrix(m["pr"]))
assert not pars and old.rank()==7 and sol[-1]==Q(-14,69)
Qbasis=[S.cancel(z.subs(t,X0)) for z in pl]
eps0=[t**6-Qbasis[0].subs(u,t),-Qbasis[1].subs(u,t)]
primitive=[S.Poly(z,u).integrate().eval(t)for z in Qbasis]
fixedout=[primitive[0]-t**7/7,primitive[1]]
delta=S.Poly(S.cancel(det2(eps0,[f.subs(t,X0)*K-o*K.subs(t,X0)
                           for f,o in zip(F,fixedout)])),t)

N8,rem=S.div(delta.as_expr(),(t-1)*t*t*(8*t-1)**2,t)
assert S.expand(rem)==0 and S.degree(N8,t)==8
N8=S.Poly(N8,a,t).clear_denoms()[1].primitive()[1].as_expr()
from flint import fmpq_mpoly_ctx,fmpq,fmpz_mod_poly_ctx,fq_default_ctx,fq_default_poly_ctx
from itertools import permutations
cctx=fmpq_mpoly_ctx.get(["a","t","v"],ordering="lex")
a0,t0,v0=cctx.gens()
def mv(f):
    return cctx.from_dict({ij:fmpq(int(k.p),int(k.q)) for ij,k in S.Poly(f,a,t,S.Symbol("v")).terms()})
mod=mv(J)
z=cctx.constant(0); o=cctx.constant(1)
C=(1-a0)
base=[o,a0,o-C*fmpq(1,8),o-C*t0,v0]
p=[z,o]   # X
for q in base:
  out=[z]*(len(p)+1)
  for j,h in enumerate(p):
     out[j]=out[j]-h*q
     out[j+1]=out[j+1]+h
  p=out
mom=[sum((h/(j+k+1) for k,h in enumerate(p)),start=z)for j in range(8)]
L=[[mom[j+k]for k in range(5)]for j in range(4)]
def det(A):
    r=cctx.constant(0)
    for p in permutations(range(len(A))):
       u=o
       for i,j in enumerate(p):u*=A[i][j]
       r+=(-1 if sum(p[i]>p[j]for i in range(len(A))for j in range(i+1,len(A)))%2 else 1)*u
    return r%mod
detpol=[det(L+[[mom[j+k+1]/(k+2)for k in range(5)]])for j in range(3)]
assert [q.degrees()for q in detpol]==[(5,5,5)]*3
print("The actual undivided second clean contact has degree eight; the three final-clock moment determinants have degree five.")
for p,degs in ((31,[1,2,5]),(103,[1,2,2,3])):
  assert S.Poly(J,a,modulus=p).is_irreducible
  K=fq_default_ctx(modulus=fmpz_mod_poly_ctx(p)([int(x)for x in reversed(S.Poly(J,a).all_coeffs())]),var="a")
  FP=fq_default_poly_ctx(K)
  av=K.gen()
  def coeff(q):
     r=[ [K(0) for i in range(q.degrees()[1]+1)] for j in range(q.degrees()[2]+1)]
     for (ia,it,iv),x in q.to_dict().items():
        r[iv][it]+=K(int(x.numerator)%p)*(av**ia)/K(int(x.denominator)%p)
     return [FP(l)for l in r]
  NP=coeff(mv(N8)%mod)[0]
  assert NP.degree()==8
  ff=NP.factor()[1]
  assert sorted(f.degree() for f,_ in ff)==degs and all(m==1 for _,m in ff)
  for f,_ in ff:
      def trim(x):
          while x and x[-1]==0:
               x.pop()
          return x
      def divrem(u,v):
         u=list(u)
         assert v
         g0,b,_=v[-1].xgcd(f)
         assert g0==1
         while len(u)>=len(v):
             dd=len(u)-len(v)
             m=(u[-1]*b)%f
             for i in range(len(v)):
                 u[dd+i]=(u[dd+i]-m*v[i])%f
             trim(u)
         return u
      def gcd(u,v):
         while v:
              u,v=v,divrem(u,v)
         return len(u)-1
      ds=[trim([g%f for g in coeff(q)])for q in detpol]
      assert [len(q)-1 for q in ds]==[5]*3 and [gcd(ds[0],ds[j])for j in (1,2)]==[0,0]
  print(f"Prime {p}: every contact factor {degs} retains both unit final-clock Sylvester determinants.")
