#!/usr/bin/env python3
"""All one-control five-shared original head chronologies, in homogeneous form."""
import sympy as S
from flint import nmod_mat
from itertools import combinations
from runpy import run_path
import contextlib,io
from hashlib import sha256
from pathlib import Path
here=Path(__file__).resolve().parent.parent
old=here/"dirk14-degree-seven-nonzero-sixth-moving-unscaled-order14-cap"
head=here/"dirk14-degree-seven-four-shared-joint-first-off"
assert sha256((old/"SHA256SUMS").read_bytes()).hexdigest()==(
    "3e4ffd802d9b3a0afd08e25bfb8ef526a2df40b42c07ff3159c242da99afc1d6")
assert sha256((old/"replay.py").read_bytes()).hexdigest()==(
    "6789137095eb69f50875706410b02b6c20b0001997684668c4b0a2a6272696f8")
assert sha256((head/"SHA256SUMS").read_bytes()).hexdigest()==(
    "f10994f9344115f30af7771bdf7b3baf6eb6d9ac2ba479df392f1828f5efd66e")
assert sha256((head/"deflation.py").read_bytes()).hexdigest()==(
    "23e1f72e41ad50121fe142a0b71b60e0262fca0a1441ece6cf077d54ecd1acfd")
with contextlib.redirect_stdout(io.StringIO()):
 m=run_path(str(old/"replay.py"))
xx=S.symbols("x")
J=S.Poly(S.jacobi(6,1,1,2*xx-1),xx).primitive()[1]
C=m["c"];H0=m["h"];G0=m["g"]

from itertools import permutations
def scalar(p,rr):
  iv=lambda z:pow(z%p,-1,p)
  mod=lambda z:int(S.numer(z))*iv(int(S.denom(z)))%p
  c,h,g=[list(map(mod,f)) for f in (C,H0,G0)]
  fail=[]; cnt=0;nzero=0
  out={}
  def row(x,y,z): return [x**j%p for j in range(6)]+[y,x*y%p,x*x*y%p,z]
  V=[row(x,y,z)for x,y,z in zip(c,h,g)]
  prim=lambda v,s:sum(v[j]*s**(j+1)*iv(j+1)for j in range(6))%p
  for O in combinations(rr,2):
    rest=tuple(x for x in rr if x not in O)
    for a in rest:
      aa=1-a
      app=tuple(x for x in rest if x!=a)
      T={x:(1-x)*iv(aa)%p for x in app}
      DD={}
      for x,t in T.items():
        D=nmod_mat(V+[row(t,0,0)],p)
        inp=nmod_mat([[x**6%p,x**3*y%p]for x,y in zip(c,h)]+[[t**6%p,0]],p)
        assert D.det()!=0
        old=D.inv()*inp
        rho=(prim([int(old[i,0])for i in range(6)],t)-t**7*iv(7))%p
        ad=prim([int(old[i,1])for i in range(6)],t)
        assert rho and ad
        DD[x]=(rho,ad,old)
      for x,y,z in permutations(app):
        cnt+=1
        u,v=T[x],T[y]
        r,d,_=DD[x]
        R,D,P=DD[y]
        ep0=(u**6-sum(int(P[i,0])*u**i for i in range(6)))%p
        ep1=(-sum(int(P[i,1])*u**i for i in range(6)))%p
        denom=(r*ep1-d*ep0)%p
        if denom==0:
          fail.append((O,a,x,y,z,(d*R-r*D)%p)); continue
        amp=(d*R-r*D)*iv(denom)%p
        r2=(R+amp*ep0)%p
        nzero+=int(r2==0)
        out[(O,a,x,y,z)]=(r,r2)
  return out,fail,cnt,nzero

from flint import nmod_poly
from functools import lru_cache
from math import prod
with contextlib.redirect_stdout(io.StringIO()):
 de=run_path(str(head/"deflation.py"))
p=1237
rr=[184,435,507,731,803,1054]
assert S.isprime(p) and len(rr)==len(set(rr))==6 and 0 not in rr and 1 not in rr
assert S.Poly(J,xx,modulus=p).monic()==S.Poly(S.prod(xx-z for z in rr),xx,modulus=p)
out,fail,cnt,nzero=scalar(p,rr)
assert (cnt,len(fail),nzero)==(360,0,0)
iv=lambda z:pow(z%p,-1,p)
mod=lambda z:int(z.numerator)*iv(int(z.denominator))%p
print("All 360 original second-old taps are determined and both sixth amplitudes are live.")
G=[{tuple(e):mod(z)for e,z in de[f].n.to_dict().items()}for f in ("f1","f2","f3")]
eps=tuple({e[:3]for e in f}for f in G)
g0={}
for u in (0,1,*rr):
 v=nmod_poly([1],p)
 for q in (0,1,*rr):
  if q!=u:v*=nmod_poly([-q,1],p)
 g0[u]=sum(int(a)*iv(j+1)for j,a in enumerate(v.coeffs()))%p
assert all(g0.values())
@lru_cache(None)
def greens(a,b,c,d):
 vv=(b*iv(a)%p,c*iv(a)%p,d*iv(a)%p)
 Z=[[v**j%p for j in range(9)] for v in vv]
 ans=[]
 for f in G:
  t={}
  for e,a in f.items():
   z=e[:3]
   q=a*prod(a[v]for a,v in zip(Z,e[3:]))%p
   t[z]=(t.get(z,0)+q)%p
  ans.append(t)
 return ans
cases=0
for (O,a,u,v,free),(F1,F2) in out.items():
 L={1:0,a:0,u:g0[u]*F1%p,v:g0[v]*F2%p}
 assert L[u] and L[v] and L[u]!=L[v]
 K={x:x*prod((x-y)%p for y in O)%p for x in L}
 for x1,x2,x3,x4 in permutations(L):
  cases+=1
  zz=[x3,x4,x2] # old de variable order j,k,h
  hh=[K[z]*iv(6*K[x1])%p for z in zz]
  slopes=[(L[x1]-L[z])%p for z in zz]
  groups={b:tuple(i for i,x in enumerate(slopes)if x==b)for b in dict.fromkeys(slopes)if b}
  ap=[nmod_poly([1,b],p)for b in groups]
  pu=[[x**i for i in range(7)]for x in ap]
  D0=greens(x1,x2,x3,x4)
  Gc=[]; deg=[]
  for E,sp in zip(D0,eps):
   st=lambda e,v:sum(e[i]for i in v)
   d=[max(st(e,v)for e in sp)for v in groups.values()]
   best=max(sum(j-st(e,v)for j,v in zip(d,groups.values()))for e in sp)
   deg.append(best)
   pol=nmod_poly([],p)
   for e,c in E.items():
    if c:
     z=c*prod(h**i for h,i in zip(hh,e))%p
     for PP,i,I in zip(pu,d,groups.values()):
      z*=PP[i-st(e,I)]
     pol+=z
   Gc.append(pol)
  assert any(f.degree()==d for f,d in zip(Gc,deg))
  assert Gc[0].gcd(Gc[1]).gcd(Gc[2]).degree()==0
assert cases==8640
print("All 8,640 one-control heads have no common root in either projective chart.")
