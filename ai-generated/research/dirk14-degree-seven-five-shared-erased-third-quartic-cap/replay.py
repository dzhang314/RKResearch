#!/usr/bin/env python3
"""Uniform literal fourth proper quartic test after one erased helper."""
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
def check_help(p,rr):
 oldout,fail,n,nzero=scalar(p,rr)
 assert not fail and n==len(oldout)==360 and not nzero
 iv=lambda z:pow(z%p,-1,p)
 rootset=(0,1,*rr)
 measure={}
 for x in rootset:
  f=nmod_poly([1],p)
  for y in rootset:
   if y!=x:f*=nmod_poly([-y,1],p)
  measure[x]=sum(int(a)*iv(j+1)for j,a in enumerate(f.coeffs()))%p
 ctr=[0]*12
 diag={}
 def snag(k,ex):
  ctr[k]+=1
  if k not in diag:diag[k]=ex
 for (off,a,u,v,f),(F1,F2) in oldout.items():
  Ln={1:0,a:0,u:measure[u]*F1%p,v:measure[v]*F2%p}
  if 0 in (Ln[u],Ln[v]) or Ln[u]==Ln[v]:
   snag(10,(off,a,u,v,f));continue
  X=(1,a,u,v,f)
  K={s:s*prod(s-q for q in off)%p for s in X}
  for z in (u,v,f):
   U=[s for s in X if s!=z]
   for s,t in permutations(U,2):
    ctr[0]+=1
    G=(off,a,u,v,f,z,s,t)
    k=t*iv(s)%p; j=z*iv(s)%p
    if (2*k-1)%p==0 or k==2:
     snag(1,G);continue
    ht=k**3*(2-k)*(j-1)*iv(6*(2*k-1)*(j-k))%p
    R=6*ht*K[s]*iv(K[t])%p
    ll=Ln.copy()
    if z==f:
     if (R-1)%p==0:
      snag(2,G);continue
     if ll[s]==ll[t]:
      ctr[3]+=1  # Both pure; b forced zero, excluded.
      continue
     b=(R*ll[t]-ll[s])*iv(R-1)%p
    else:
     b=ll[z]
     if f not in (s,t):
      if (R*(b-ll[t])-b+ll[s])%p==0:
       snag(4,G)
      else:
       ctr[5]+=1
      continue
     if s==f:
      ll[f]=(b-R*(b-ll[t]))%p
     else:
      ll[f]=(b-(b-ll[s])*iv(R))%p
    if b==0:
     snag(6,G);continue
    k3s=3*iv(2)%p
    k3t=(1+k-k**3*(2-k)*iv(12*ht))%p
    k4s=9*iv(5)%p
    k4t=((1+k)*k3t-k-k**4*(5-3*k)*iv(60*ht))%p
    k4z=(1+k+k*k)%p
    for x in U:
     if x in (s,t):continue
     C=x*iv(s)%p
     k3=(k3s+(C-1)*(k3t-k3s)*iv(k-1))%p
     nodes=(1,k,j)
     cf=(k4s,k4t,k4z)
     k4=(sum(h*prod((C-bb)*iv(a-bb)for bb in nodes if bb!=a)for a,h in zip(nodes,cf)))%p
     j4=C**3*(-k*iv(6)+(1+k)*C*iv(12)-C*C*iv(20))%p
     ch=(k+C+k*C)-(1+k+C)*k3+k4
     err=(6*K[s]*(b-ll[x])*j4+K[x]*(b-ll[s])*ch)%p
     ctr[7]+=1
     if err==0:snag(8,G+(x,))
 assert not diag,diag
 return ctr
p=4253;rr=[630,1120,1930,2324,3134,3624]
assert S.isprime(p) and len(rr)==len(set(rr))==6 and 0 not in rr and 1 not in rr
assert S.Poly(J,xx,modulus=p).monic()==S.Poly(S.prod(xx-z for z in rr),xx,modulus=p)
t,z,c=S.symbols("t z c")
P=xx*(xx-1)*(xx-t)
assert S.expand(S.integrate(xx*P,(xx,0,t))-t**4*(5-3*t)/60)==0
V=P*(xx-c)
assert S.expand(S.integrate(V,(xx,0,c))-c**3*(-t/6+(1+t)*c/12-c*c/20))==0
assert check_help(p,rr)==[12960,0,0,720,0,4320,0,15840,0,0,0,0]
print("All 12,960 original erased-third heads are screened, and all 15,840 actual next quartic placements fail.")
