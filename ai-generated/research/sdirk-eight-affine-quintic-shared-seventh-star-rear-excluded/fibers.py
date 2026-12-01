from original import build
from flint import nmod_poly,fq_default_ctx,fq_default_poly_ctx,fmpz_mod_poly_ctx
from functools import lru_cache
from pathlib import Path
from math import prod
import json
def hor(c,x):
 z=x*0
 for a in list(c)[::-1]:z=z*x+a
 return z
def normres(a,b):
 if b.is_zero():return a[0]*0
 if b.degree()==0:return b[0]**a.degree()
 r=a%b;return (-1)**(a.degree()*b.degree())*b.leading_coefficient()**(a.degree()-r.degree())*normres(b,r)

def mod(f,p,v,u,j):
 dd={}
 for h,n in f.to_dict().items():i=h[1];k=h[j] if j!=1 else 0;dd[i,k]=(dd.get((i,k),0)+int(n.p)*pow(int(n.q),-1,p)*pow(v,h[5],p)*pow(u,h[4],p))%p
 return [nmod_poly([dd.get((i,k),0) for i in range(f.degrees()[1]+1)],p) for k in range(1+(f.degrees()[j] if j!=1 else 0))]
@lru_cache(None)
def getP(st):return json.loads((Path(__file__).resolve().parents[1]/'sdirk-eight-clean-front-universal-fifth-clock/polynomials.json').read_text())['Star' if st else 'Arith']
def go(p,u,v,st,strict=False):
 E,B,rd,cl0,ck0,D0=build(st);ee,bb,rr,ll,kk,dd0=(mod(f,p,v,u,j) for f,j in ((E,2),(B,0),(rd,1),(cl0,1),(ck0,1),(D0,1)));rr,ll,kk,dd0=rr[0],ll[0],kk[0],dd0[0];assert (ll.degree(),kk.degree(),ll.gcd(kk).degree())==(6,4,0);assert rr.degree()==(34 if st else 38)
 A=(2+2*v)%p;Bc=(2-2*v if st else 3+4*v)%p;res=[];items=[]
 for fg,ng in rr.factor()[1]:
  dg=fg.degree();F=fq_default_ctx(modulus=fmpz_mod_poly_ctx(p)(list(map(int,fg.coeffs()))));P=fq_default_poly_ctx(F);g=F.gen() if dg>1 else F(-int(fg[0]));s=P.gen();ev=lambda z:hor(list(map(int,z.coeffs())),g)
  E4=P([ev(z) for z in ee]);BB=P([ev(z)*g**i for i,z in enumerate(bb)]);ss=E4.gcd(BB);gs=[g,ev(ll),ev(kk),ev(dd0),1-g*(u+A),1-g*(u+Bc),1-g*(1+A),1-g*(1+Bc)];bad=[i for i,x in enumerate(gs) if x.is_zero()]
  if (ng,E4.degree(),BB.degree(),ss.degree(),bad)!=(1,2,3,1,[]):
   print('seven star exceptional',p,u,v,st,dg,ng,E4.degree(),BB.degree(),ss.degree(),bad,flush=True)
   if strict:assert False
   continue
  S=-ss[0]/ss[1];q2,r=divmod(BB,s-S);assert r.is_zero() and q2.degree()==2
  P5=P.zero()
  for i,j,h,t,n,d in getP(st):P5+=s**i*g**j*S**h*F(v)**t*F(n)/F(d)
  h=q2.gcd(P5);res.append((dg,P5.degree(),h.degree()))
  if h.degree():print('seven star fifth remaining',p,u,v,st,dg,P5.degree(),h.degree(),flush=True)
  assert h.degree()==0 and P5.degree()==2;w=int(normres(q2,P5).norm())%p;assert w;items.append((fg,w))
 print('marked seventh true symmetric rear and missing fifth',p,u,v,st,sorted(res),flush=True)
 assert sum(f.degree() for f,z in items)==rr.degree();return rr,items
