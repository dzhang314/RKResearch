#!/usr/bin/env python3
"""All fourth-proper erased heads: affine scalar calibration and true third read."""
import sympy as S
from flint import nmod_mat
from itertools import combinations
from runpy import run_path
import contextlib,io
from hashlib import sha256
from pathlib import Path
here=Path(__file__).resolve().parent.parent
old=here/"dirk14-degree-seven-nonzero-sixth-moving-unscaled-order14-cap"
for name,sha in (
    ("SHA256SUMS","3e4ffd802d9b3a0afd08e25bfb8ef526a2df40b42c07ff3159c242da99afc1d6"),
    ("replay.py","6789137095eb69f50875706410b02b6c20b0001997684668c4b0a2a6272696f8"),
):
 assert sha256((old/name).read_bytes()).hexdigest()==sha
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
from math import prod

from functools import lru_cache
def check_four(p,rr):
 oldout,fail,n,nz=scalar(p,rr)
 assert not fail and n==len(oldout)==360 and not nz
 iv=lambda z:pow(z%p,-1,p)
 rootset=(0,1,*rr)
 measure={}
 for x in rootset:
  f=nmod_poly([1],p)
  for y in rootset:
   if y!=x:f*=nmod_poly([-y,1],p)
  measure[x]=sum(int(a)*iv(j+1)for j,a in enumerate(f.coeffs()))%p
 ctr=[0]*10
 diag={}
 def snag(k,ex):
  ctr[k]+=1
  if k not in diag:diag[k]=ex
 def affine(t,v,y,w,g):
  return (y+(g-t)*(w-y)*iv(v-t))%p
 def calc(k,l,b,ht,hu):
  k3s=3*iv(2)%p
  k3t=(1+k-k**3*(2-k)*iv(12)*ht)%p
  k3u=affine(1,k,k3s,k3t,l)
  k3b=affine(1,k,k3s,k3t,b)
  k4s=9*iv(5)%p
  k4t=((1+k)*k3t-k-k**4*(5-3*k)*iv(60)*ht)%p
  j4l=l**3*(-k*iv(6)+(1+k)*l*iv(12)-l*l*iv(20))%p
  c=(k+l+k*l)%p
  k4u=((1+k+l)*k3u-c-j4l*hu)%p
  nodes=(1,k,l);cf=(k4s,k4t,k4u)
  k4b=sum(n*prod((b-m)*iv(a-m)for m in nodes if m!=a)for a,n in zip(nodes,cf))%p
  return ((k4b-(1+k+l)*k3b+c)%p,k3u)
 @lru_cache(None)
 def basis(X):
  h=[]
  for x in X:
   P=nmod_poly([1],p)
   for a in X:
    if a!=x:P*=nmod_poly([-a,1],p)
   h.append([int(a)*iv(int(P(x)))%p for a in P.coeffs()])
  return h
 def row(X,x,ds):
  return [(sum(a*x**(j+1)*iv(j+1)for j,a in enumerate(P))
          +sum(a*P[j]for j,a in ds.items()))%p for P in basis(X)]
 dot=lambda a,b:sum(x*y for x,y in zip(a,b))%p
 for (off,a,u,v,f),(F1,F2) in oldout.items():
  Ln={1:0,a:0,u:measure[u]*F1%p,v:measure[v]*F2%p}
  if 0 in (Ln[u],Ln[v]) or Ln[u]==Ln[v]:
   snag(8,(off,a,u,v,f));continue
  X=(1,a,u,v,f)
  K={s:s*prod(s-w for w in off)%p for s in X}
  for z in (u,v,f):
   A=[x for x in X if x!=z]
   for s,t,q in permutations(A,3):
    ctr[0]+=1
    G=(off,a,u,v,f,z,s,t,q)
    k,l,b=[d*iv(s)%p for d in (t,q,z)]
    C=lambda x:6*K[s]*iv(K[x])%p
    if z==f:
     uv=[(C(x),C(x)*(Ln[s]-Ln[x])%p)for x in (t,q)]
    else:
     L0=Ln[z]
     if f not in (s,t,q):
      h,j=[C(x)*(L0-Ln[x])*iv(L0-Ln[s])%p for x in (t,q)]
      if calc(k,l,b,h,j)[0]==0:snag(1,G)
      else:ctr[2]+=1
      continue
     if f==s:
      uv=[(0,C(x)*(L0-Ln[x])%p)for x in (t,q)]
     else:
      uv=[((C(x)*(L0-Ln[x])*iv(L0-Ln[s]))%p,0)if x!=f else (0,1)for x in (t,q)]
    z0,z1=[calc(k,l,b,*[(r+c*d)%p for r,c in uv])[0]for d in (0,1)]
    w=(z1-z0)%p
    if not w:
     snag(3,G);continue
    y=-z0*iv(w)%p
    Ht,Hu=[(r+c*y)%p for r,c in uv]
    if 0 in (Ht,Hu):
     snag(4,G);continue
    assert calc(k,l,b,Ht,Hu)[0]==0
    k3u=calc(k,l,b,Ht,Hu)[1]
    Ht,Hu=iv(Ht),iv(Hu)
    a1=row((0,1,k),k,{2:Ht})
    a2=row((0,1,k,l),l,{2:Hu,3:Hu*k3u%p})
    f1=(dot(a2,[0,iv(6),Ht,Hu])-
        Hu*affine(1,k,iv(2),dot(a1,[0,iv(6),Ht])*iv(Ht)%p,l))%p
    ctr[5]+=1
    if f1==0:snag(6,G)
 assert not diag,diag
 return ctr

p=3203
rr=[212,575,1122,2082,2629,2992]
assert S.isprime(p) and len(rr)==len(set(rr))==6 and 0 not in rr and 1 not in rr
assert S.Poly(J,xx,modulus=p).monic()==S.Poly(S.prod(xx-z for z in rr),xx,modulus=p)
t,u=S.symbols("t u")
P=xx*(xx-1)*(xx-t)*(xx-u)
assert S.expand(S.integrate(P,(xx,0,u))-u**3*(-t/6+(1+t)*u/12-u*u/20))==0
assert check_four(p,rr)==[25920,0,4320,0,0,21600,0,0,0,0]
print("All 25,920 erased-fourth heads fail either the true helper quartic or the original third marked read.")
