#!/usr/bin/env python3
"""All fifth-proper erased heads: true quintic and two literal marked reads."""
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

def check_five(p,rr):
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
 ctr=[0]*11
 diag={}
 def snag(k,ex):
  ctr[k]+=1
  if k not in diag:diag[k]=ex
 def aff(t,v,y,w,g):
  return (y+(g-t)*(w-y)*iv(v-t))%p
 def inter(nodes,Y,x):
  return sum(a*prod((x-z)*iv(y-z)for z in nodes if z!=y) for a,y in zip(Y,nodes))%p
 @lru_cache(None)
 def prep(k,l,v,b):
  S0=(1+k+l+v)%p
  S1=(k+l+v+k*l+k*v+l*v)%p
  S2=(k*l+k*v+l*v+k*l*v)%p
  J5=(v**6*iv(6)-S0*v**5*iv(5)+S1*v**4*iv(4)-S2*v**3*iv(3)+k*l*v**3*iv(2))%p
  return S0,S1,S2,J5
 def calc(k,l,v,b,it,iu,ivv):
  k3s=3*iv(2)%p
  k3t=(1+k-k**3*(2-k)*iv(12)*it)%p
  k3u=aff(1,k,k3s,k3t,l)
  k3v=aff(1,k,k3s,k3t,v)
  k3b=aff(1,k,k3s,k3t,b)
  k4s=9*iv(5)%p
  k4t=((1+k)*k3t-k-k**4*(5-3*k)*iv(60)*it)%p
  j4l=l**3*(-k*iv(6)+(1+k)*l*iv(12)-l*l*iv(20))%p
  c=(k+l+k*l)%p
  k4u=((1+k+l)*k3u-c-j4l*iu)%p
  k4v=inter((1,k,l),(k4s,k4t,k4u),v)
  k4b=inter((1,k,l),(k4s,k4t,k4u),b)
  S0,S1,S2,J5=prep(k,l,v,b)
  k5s=2
  k5t=((1+k)*k4t-k*k3t-k**5*(3-2*k)*iv(60)*it)%p
  jxp=l**4*(-k*iv(12)+(1+k)*l*iv(20)-l*l*iv(30))%p
  k5u=((1+k+l)*k4u-c*k3u+k*l-jxp*iu)%p
  k5v=(S0*k4v-S1*k3v+S2-J5*ivv)%p
  k5b=inter((1,k,l,v),(k5s,k5t,k5u,k5v),b)
  return ((k5b-S0*k4b+S1*k3b-S2)%p,k3u,k3v,k4v)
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
   for s,t,q,x4 in permutations(A):
    ctr[0]+=1
    G=(off,a,u,v,f,z,s,t,q,x4)
    k,l,v0,b=[d*iv(s)%p for d in (t,q,x4,z)]
    C=lambda x:6*K[s]*iv(K[x])%p
    if z==f:
     uv=[(C(x),C(x)*(Ln[s]-Ln[x])%p)for x in (t,q,x4)]
    else:
     L0=Ln[z]
     if f==s:
      uv=[(0,C(x)*(L0-Ln[x])%p)for x in (t,q,x4)]
     else:
      uv=[((C(x)*(L0-Ln[x])*iv(L0-Ln[s]))%p,0)if x!=f else (0,1)for x in (t,q,x4)]
    z0,z1=[calc(k,l,v0,b,*[(r+c*d)%p for r,c in uv])[0]for d in (0,1)]
    w=(z1-z0)%p
    if not w:
     snag(3,G);continue
    y=-z0*iv(w)%p
    It,Iu,Iv=[(r+c*y)%p for r,c in uv]
    if 0 in (It,Iu,Iv):
     snag(4,G);continue
    f0,k3u,k3v,k4v=calc(k,l,v0,b,It,Iu,Iv)
    assert f0==0
    Ht,Hu,Hv=iv(It),iv(Iu),iv(Iv)
    h=[0,iv(6),Ht,Hu,Hv]
    a1=row((0,1,k),k,{2:Ht})
    a2=row((0,1,k,l),l,{2:Hu,3:Hu*k3u%p})
    k1t=dot(a1,h)*It%p
    f1=(dot(a2,h)-Hu*aff(1,k,iv(2),k1t,l))%p
    if f1:
     ctr[5]+=1
     continue
    a3=row((0,1,k,l,v0),v0,{2:Hv,3:Hv*k3v%p,4:Hv*k4v%p})
    f2=(dot(a3,h)-Hv*aff(1,k,iv(2),k1t,v0))%p
    if f2:
     ctr[6]+=1
     continue
    snag(9,G)
 assert not diag,diag
 return ctr

p=1237
rr=[184,435,507,731,803,1054]
assert S.isprime(p) and len(rr)==len(set(rr))==6 and 0 not in rr and 1 not in rr
assert S.Poly(J,xx,modulus=p).monic()==S.Poly(S.prod(xx-z for z in rr),xx,modulus=p)
t,u,v=S.symbols("t u v")
P=xx*(xx-1)*(xx-t)
assert S.expand(S.integrate(xx**2*P,(xx,0,t))-t**5*(3-2*t)/60)==0
W=P*(xx-u)
assert S.expand(S.integrate(xx*W,(xx,0,u))-u**4*(-t/12+(1+t)*u/20-u*u/30))==0
A=1+t+u+v
B=t+u+v+t*u+t*v+u*v
CCC=t*u+t*v+u*v+t*u*v
assert S.expand(S.integrate(W*(xx-v),(xx,0,v))-
    (v**6/6-A*v**5/5+B*v**4/4-CCC*v**3/3+t*u*v**3/2))==0
assert check_five(p,rr)==[25920,0,0,0,0,25848,72,0,0,0,0]
print("All 25,920 erased-fifth heads fail the original third or fourth marked read after the true quintic calibration.")
