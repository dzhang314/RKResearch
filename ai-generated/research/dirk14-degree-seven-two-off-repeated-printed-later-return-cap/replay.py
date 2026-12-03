#!/usr/bin/env python3
"""Actual later printed-repeat quartic tests, with old control left undivided."""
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

def check(p,roots):
 O,F,n,nzero=scalar(p,roots)
 assert not F and not nzero and n==len(O)==360
 iv=lambda z:pow(z%p,-1,p)
 allx=(0,1,*roots)
 mu={}
 for x in allx:
  P=nmod_poly([1],p)
  for y in allx:
   if x!=y:P*=nmod_poly([-y,1],p)
  mu[x]=sum(int(a)*iv(i+1)for i,a in enumerate(P.coeffs()))%p
 ct=[0]*10;bad={}
 def miss(k,ex):
  ct[k]+=1
  if k not in bad:bad[k]=ex
 plus=lambda a,b:tuple((x+y)%p for x,y in zip(a,b))
 mul=lambda a,b:tuple(x*b%p for x in a)
 sub=lambda a,b:plus(a,mul(b,-1))
 aff=lambda a,b:a[0]*b[1]-a[1]*b[0]
 for (off,a,u,v,f),(F1,F2) in O.items():
  L={1:0,a:0,u:mu[u]*F1%p,v:mu[v]*F2%p}
  if 0 in (L[u],L[v]) or L[u]==L[v]:
   miss(8,(off,a,u,v,f));continue
  M=(1,a,u,v,f)
  for q in (u,v,f):
   if q==f:
    b=(0,1);LL={x:(L[x],0)for x in M if x!=q}
   else:
    b=(L[q],0);LL={x:((L[x],0)if x!=f else (0,1))for x in M if x!=q}
   ell={x:mul(sub(b,Lx),iv(x*(x-q)*prod(x-y for y in off)))for x,Lx in LL.items()}
   for ps in (u,v,f):
    if ps==q:continue
    for rx,tx,sx in permutations([x for x in LL if x!=ps]):
     ct[0]+=1
     data=(off,a,u,v,f,q,ps,rx,tx,sx)
     r=rx*iv(ps)%p;t=tx*iv(ps)%p;s=sx*iv(ps)%p
     if 0 in ((r-2*t)%p,(2*r-t)%p):
      miss(1,data);continue
     gr=r**3*iv(36*(r-1))%p
     gt=t**3*(2*r-t)*iv(36*(1-r)*(r-2*t))%p
     J=lambda x,u,v:(x**3*(-u*v*iv(6)+(u+v)*x*iv(12)-x*x*iv(20)))%p
     Br=-J(r,1,t)*iv(gr)%p  # P=X(X-1)(X-r)(X-t), evaluation at r.
     Bt=-J(t,1,r)*iv(gt)%p
     B1=(Br+(1-r)*(Bt-Br)*iv(t-r))%p
     cr=mul(ell[rx],gr)
     A=sub(cr,mul(ell[tx],gt))
     B2=plus(mul(ell[ps],J(1,r,t)),mul(cr,B1))
     delta=3*(1-r)*(2-r)%p
     q4r=((1+r)*delta - r**4*(5-3*r)*iv(60*gr))%p
     q4t=((1+r+t)*delta - J(t,1,r)*iv(gt))%p
     q4s=(q4r+(s-r)*(q4t-q4r)*iv(t-r))%p
     V4=(q4s-(r+t+s)*delta-6*(1-r)*(1-t)*(1-s))%p
     B3=plus(mul(ell[sx],J(s,r,t)),mul(cr,V4))
     for at,B in ((2,B2),(5,B3)):
      if q!=f and f==(sx if at==2 else ps):
       assert A[1]==B[1]==0
       if A[0] or B[0]:ct[at+1]+=1
       else:miss(at+2,("const",data,A,B))
       continue
      if aff(A,B):ct[at]+=1
      else:miss(at+2,("lin",data,A,B))
 assert not bad,bad
 return ct

p=4253
rr=[630,1120,1930,2324,3134,3624]
assert S.isprime(p) and len(rr)==len(set(rr))==6 and 0 not in rr and 1 not in rr
assert S.Poly(J,xx,modulus=p).monic()==S.Poly(S.prod(xx-z for z in rr),xx,modulus=p)
s,t,z=S.symbols("s t z")
P=xx*(xx-s)*(xx-t)*(xx-z)
assert S.expand(S.integrate(P,(xx,0,z))-z**3*(-s*t/6+(s+t)*z/12-z*z/20))==0
g=t**3/(36*(t-1));delta=3*(1-t)*(2-t)
A=6*(1-t)*(1-z)-delta
assert S.cancel(A-3*(1-t)*(t-2*z))==0
assert S.cancel(S.integrate(xx*(xx-t)*(xx-z),(xx,0,z))-
                A*z**3*(2*t-z)/(36*(1-t)*(t-2*z)))==0
assert check(p,rr)==[12960,0,11520,1440,0,8640,4320,0,0,0]
print("All 12,960 literal heads fail both later-return quartic cases, with the exact constant branches retained.")
