#!/usr/bin/env python3
"""Uniform 35-monomial and 210-ordered-root real old-hull rank certificate."""
import contextlib
from hashlib import sha256
import io
from pathlib import Path
from runpy import run_path

import sympy as S
from flint import fmpz_mod_mpoly_ctx

bank=Path(__file__).resolve().parent.parent/"dirk14-degree-seven-nonzero-sixth-scaled-real-clean-bank"
assert sha256((bank/"SHA256SUMS").read_bytes()).hexdigest()==(
    "86c02ea0753c65ca29c516ce1499a4f866065ff91263fab6fd1728837184629c")
assert sha256((bank/"replay.py").read_bytes()).hexdigest()==(
    "fc77bccf85017025bf43f557b3f591486273f5454e8e56e1d8b9ef2cbd801152")
with contextlib.redirect_stdout(io.StringIO()):
    old=run_path(str(bank/"replay.py"))
u,t,a,Q,J,K,F,eps,pl,m=[old[k]for k in ("u","t","a","Q","J","K","F","eps","pl","m")]
rho,ad=F
C=m["P"]
A9=S.Matrix(m["F"]+m["pad"][:2]+[m["rho"]]).T
v,free=A9.gauss_jordan_solve(S.Matrix(m["pr"]))
assert not free and A9.rank()==7 and v[-1]==Q(-14,69)
assert S.cancel(ad+Q(14,69)*rho-
    t**3*(t-1)**3*(5*t-2)**2*(7*t-6)**2/(7245*C))==0
assert S.cancel(ad - 2*t**3*(t-1)**3*(23*t*t-38*t+16)/(2835*C))==0

# Use first nine plus earlier clean u for the second row; its self is free
# even at a zero of the alternate pivot C(t).
swap=lambda q:q.subs({u:t,t:u},simultaneous=True)
E0,E1=[S.factor(swap(q))for q in eps]
V=[S.Poly(swap(q),t).integrate().as_expr()for q in pl]
V[0]-=t**7/7
w0,w1=[S.cancel(r.subs(t,u)*K-s*K.subs(t,u))for r,s in zip(F,V)]
num,den=S.fraction(S.cancel(E0*w1-E1*w0))
assert S.expand(den-99225*C.subs(t,u))==0
collision=u*t**2*(t-1)*(t-u)**2
F0,rem=S.div(num,collision,t)
assert S.expand(rem)==0
Fmon=S.Poly(F0,u,t,a).clear_denoms()[1].primitive()[1]
assert Fmon.degree_list()==(8,8,6)
assert S.Poly(J,a,modulus=31).is_irreducible
# The 60 Jacobi-subset check points have the original u denominator live:
# this is a degree-preserving relative resultant at one split place.
jp=S.Poly(J,a,modulus=131)
rr=[k for k in range(131)if jp.eval(k)==0]
assert len(rr)==6 and 128 in rr and jp.LC() != 0
assert all(int(C.subs(t,(1-r)*pow(1-128,-1,131)%131))%131!=0 for r in rr)
print("Literal self-free contact factors, original rank exception and six Jacobi-root denominator guards checked.")
from flint import nmod_mat
from itertools import combinations, permutations, product
p,aa=131,128
mctx=fmpz_mod_mpoly_ctx.get(('b0','b1','b2'),p,ordering='lex')
b0,b1,b2=mctx.gens()
zero=mctx.constant(0); one=mctx.constant(1)
iv=lambda k:pow(k,-1,p)
B=[b0,b1,b2,one]
for z in (zero,one,aa):
    B0=[zero]*(len(B)+1)
    for i,x in enumerate(B):
        B0[i]=B0[i]-x*z
        B0[i+1]=B0[i+1]+x
    B=B0
m=[sum((x*iv(i+j+1)for i,x in enumerate(B)),start=zero)for j in range(8)]
LL=[[m[i+j]for j in range(5)]for i in range(4)]
TT=[[m[i+j+1]*iv(j+2)for j in range(5)]for i in range(3)]
def det(A):
  n=len(A); r=zero
  for p0 in permutations(range(n)):
    q=one
    for i,j in enumerate(p0):q*=A[i][j]
    s=sum(p0[i]>p0[j]for i in range(n)for j in range(i+1,n))
    r+=(-q if s%2 else q)
  return r
minors=[det([(LL+TT)[i]for i in ix])for ix in combinations(range(7),5)]
mon=sorted([m for m in product(range(6),repeat=3)if sum(m)<=5],key=lambda m:(sum(m),m))
low,high=mon[:35],mon[35:]
DD=[z.to_dict()for z in minors]
ln=nmod_mat([[d.get(k,0)for k in low]for d in DD],p)
hn=nmod_mat([[d.get(k,0)for k in high]for d in DD],p)
assert hn.rank()==21
print("Prime 131 at a=128: all 21 degree-five minor leaders are independent.")
RR=-(hn.inv()*ln)
BB=[]
for j in range(3):
    col=[]
    for m in low:
        k=tuple(a+int(i==j)for i,a in enumerate(m))
        if sum(k)<=4:
            col.append([int(i==k)for i in low])
        else:
            col.append(RR.tolist()[high.index(k)])
    BB.append(nmod_mat(col,p).transpose())
assert all(x*y==y*x for x,y in combinations(BB,2))
mc=lambda n:nmod_mat([[int(i==j)for i in range(n)]for j in range(n)],p)
mz=lambda n:nmod_mat(n,n,p)
def blocks(bs):
    ll=[[q.tolist()for q in r]for r in bs]
    n=len(ll[0][0]); ans=[]
    for r in ll:
       for i in range(n):
           ans.append([z for q in r for z in q[i]])
    return nmod_mat(ans,p)
A0,A1,A2=BB; I=mc(35); Z=mz(35)
NX=blocks([[Z,Z,-A0],[I,Z,-A1],[Z,I,-A2]])
LA0,LA1,LA2=[blocks([[v,Z,Z],[Z,v,Z],[Z,Z,v]])for v in BB]
IZ=mc(105); ZZ=mz(105)
NY=blocks([[ZZ,-(NX*NX+LA2*NX+LA1)],[IZ,-(NX+LA2)]])
MX=blocks([[NX,ZZ],[ZZ,NX]])
MM0,MM1,MM2=[blocks([[v,ZZ],[ZZ,v]])for v in (LA0,LA1,LA2)]
assert MX*NY==NY*MX
b=S.Poly(Fmon.as_expr().subs(a,aa),u,t)
II=mc(210)
U=(II-MX)*iv(1-aa)
T=(II-NY)*iv(1-aa)
MU=[II];MT=[II]
for _ in range(8):
    MU.append(MU[-1]*U)
    MT.append(MT[-1]*T)
F=mz(210)
for (i,j),k in b.terms():
    F+=(MU[i]*MT[j])*(int(k)%p)
assert F.rank()==150
print("Actual ordered-root contact matrix has rank 150 on the 210-dimensional reduction.")
