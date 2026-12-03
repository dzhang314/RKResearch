#!/usr/bin/env python3
"""Last all-live five-overlap chronology; exact height driver and finite algebra."""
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
for path,sha in (
    (old/"SHA256SUMS","3e4ffd802d9b3a0afd08e25bfb8ef526a2df40b42c07ff3159c242da99afc1d6"),
    (old/"replay.py","6789137095eb69f50875706410b02b6c20b0001997684668c4b0a2a6272696f8"),
    (head/"SHA256SUMS","f10994f9344115f30af7771bdf7b3baf6eb6d9ac2ba479df392f1828f5efd66e"),
    (head/"deflation.py","23e1f72e41ad50121fe142a0b71b60e0262fca0a1441ece6cf077d54ecd1acfd"),
):
 assert sha256(path.read_bytes()).hexdigest()==sha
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
j0,k0,h0,t0,u0,v0=[de[z]for z in ("j","k","h","t","u","v")]
la=6*h0*(2*t0-1)*(t0-u0)-t0**3*(t0-2)*(u0-1)
lc=6*h0*(u0-1)*(u0-2)-t0*(t0-u0)*(2*t0-u0)
assert de["qr"]==(
    de["cubic"]**2*h0**6*t0**4*u0**18*v0**8*(v0-1)**4*(u0-1)**12*
    (u0-v0)**4*(t0-1)**10*(t0-v0)**4*(t0-u0)**12*
    (6*h0-t0)*(6*h0-t0**2)**2*(6*h0-t0**3)**3*la*lc/43332248178524160000)
g=de["f1"].n
assert g.derivative("j").derivative("j")/2==t0*(t0-1)*la/12
assert g.subs({"j":0})==-(t0-1)*h0*lc*u0**4/72
print("The literal fourth resultant gives the checked degree-eight height driver and both true third-read reductions.")
p=4253
rr=[630,1120,1930,2324,3134,3624]
assert S.isprime(p) and len(rr)==len(set(rr))==6 and 0 not in rr and 1 not in rr
assert S.Poly(J,xx,modulus=p).monic()==S.Poly(S.prod(xx-z for z in rr),xx,modulus=p)
out,fail,cnt,nzero=scalar(p,rr)
assert (cnt,len(fail),nzero)==(360,0,0)
iv=lambda z:pow(z%p,-1,p)
mod=lambda z:int(z.numerator)*iv(int(z.denominator))%p
assert cnt==len(out)==360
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

from flint import fq_default_ctx,fq_default_poly_ctx,fmpz_mod_poly_ctx
fp=fmpz_mod_poly_ctx(p)
cube={e:mod(c)for e,c in de["cubic"].to_dict().items()}
@lru_cache(None)
def build(s,t,u,v):
 t,u,v=t*iv(s)%p,u*iv(s)%p,v*iv(s)%p
 if not (t-u)%p or not (2*t-1)%p or not (u-2)%p:
  return ("geom-pole",)
 a=t**3*(t-2)*(u-1)*iv(6*(2*t-1)*(t-u))%p
 c=t*(t-u)*(2*t-u)*iv(6*(u-1)*(u-2))%p
 T0=[0]*4
 for e,x in cube.items():
  T0[e[2]]=(T0[e[2]]+x*t**e[3]*u**e[4]*v**e[5])%p
 if T0[3]==0:return ("cube-lead",)
 parts=[("t",nmod_poly([-t*iv(6),1],p)),
        ("t2",nmod_poly([-t*t*iv(6),1],p)),
        ("t3",nmod_poly([-t**3*iv(6),1],p)),
        ("A",nmod_poly([-a,1],p)),
        ("C",nmod_poly([-c,1],p))]
 for poly,e in nmod_poly(T0,p).factor()[1]:
  parts.append(("cube",poly))
 ret=[]
 for name,poly in parts:
  if poly.degree()==1 and poly[0]==0:return ("zero-h",name)
  ctx=fq_default_ctx(modulus=fp([int(x)for x in poly.coeffs()]),check_prime=False,check_modulus=False)
  pf=fq_default_poly_ctx(ctx)
  hh=ctx.gen()
  if poly.degree()==1:
   # The generator of a degree-one residue algebra is its literal root.
   assert hh==ctx(int(-poly[0]))
  H=[hh**j for j in range(3)]
  D0=greens(s,(t*s)%p,(u*s)%p,(v*s)%p)
  D=[]
  for E in D0:
   CC={}
   for (i,j,k),co in E.items():
    CC[i,j]=CC.get((i,j),ctx.zero())+co*H[k]
   D.append(CC)
  F=pf([D[0].get((i,0),ctx.zero())for i in range(3)])
  if name=="C":
   if not F[0].is_zero():return ("bad-exact-const",name)
   F=F//pf([0,1])
  if F.degree()!=(1 if name in ("C","A")else 2)or F[0].is_zero():
   return ("bad-f1-live",name,str(F))
  ret.append((name,pf,ctx,hh,D,F.monic()))
 return ret
go=[0]*10; bad={}
def hit(ev,info):
 go[ev]+=1
 if ev not in bad:bad[ev]=info
for (O,a,u,v,f),(F1,F2) in out.items():
 L={1:0,a:0,u:g0[u]*F1%p,v:g0[v]*F2%p}
 assert L[u] and L[v] and L[u]!=L[v]
 K={x:x*prod(x-y for y in O)%p for x in L}
 for x2,x3,x4,x5 in permutations(L):
  go[0]+=1
  datum=(O,a,u,v,f,x2,x3,x4,x5)
  polys=build(f,x2,x3,x4)
  if isinstance(polys,tuple):
   hit(1,(datum,polys));continue
  ph=K[x2]*(L[x3]-L[x4])%p
  pj=K[x3]*(L[x4]-L[x2])%p
  pk=K[x4]*(L[x2]-L[x3])%p
  for name,pf,ctx,hh,Ds,F in polys:
   go[2]+=1
   if pk==0:
    go[3]+=1
    assert pj and ph
    J0=-(pj*iv(ph)%p)*hh
    if F(J0).is_zero():
     hit(4,(datum,name,str(F)))
    continue
   Jv=pf.gen()
   D=pj*hh+ph*Jv
   N=-pk*hh*Jv
   pv=[]
   for q in (1,2):
    P0=pf([])
    d=3-q
    for (i,j),a0 in Ds[q].items():
     if not a0.is_zero():P0+=a0*Jv**i*N**j*D**(d-j)
    pv.append(P0)
   pgcd=F.gcd(pv[0]).gcd(pv[1])
   if pgcd.degree()!=0:
    hit(6,(datum,name,str(F),str(pgcd),str(pgcd.gcd(D))))
assert go==[8640,0,59328,10056,0,0,0,0,0,0] and not bad
print("All 8,640 first-free heads fail in the checked finite height algebra.")
