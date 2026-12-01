"""Separate literal rooted sections; elementary-symmetric lex descent, base/extension grid for all companions."""
from pathlib import Path
from importlib.machinery import SourceFileLoader
from flint import fmpz_mpoly_ctx as ZZ,fmpz_poly as Z,nmod_poly as F,fmpz_mod_mpoly_ctx as FC,fq_default_ctx as Field,fq_default_poly_ctx as FP
from functools import reduce
import json
D=Path(__file__).resolve().parent;lit=SourceFileLoader('verticalLiteralQuartic',str(D.parent/'sdirk-eight-depth-nine-unequal-ratios-finite-diagonals/direct.py')).load_module()
def source():
 Z2=ZZ.get(('u','v'));u,v=Z2.gens();gsp=ZZ.get(('g','S','P'));vals=[[]for _ in range(5)]
 for g in range(2,45):
  co=lit.old.qco(g,u,v);W=lit.old.coefficients(g,u,v,0,0,True)[2][0][0]
  h=g**4*u**3*(u-1)**2*(u-2)*v**3*(v-1)**2*(v-2)
  def dv(a,b):
   x,r=divmod(a,b);assert r.is_zero();return x
  co=[dv(x,h)for x in co];fs=[dv(co[0],W),co[1]+co[2],dv(co[1]-co[2],u-v),co[3],lit.redQ(g,u,v)]
  for w,l in zip(fs,vals):
   words={}
   while not w.is_zero():
    (i,j),a=next(iter(w.terms()));assert i>=j;words[(i-j,j)]=int(a);w-=a*(u+v)**(i-j)*(u*v)**j
   l.append(words)
 res=[]
 for d in vals:
  keys=set.union(*(set(q)for q in d));co={}
  for j,k in keys:
   v=lit.old.B.interpolate([dd.get((j,k),0)for dd in d])
   for i,a in enumerate(v):
    if a:co[i,j,k]=int(a)
  w=gsp.from_dict(co);res.append(w//w.content())
 assert [x.degrees()for x in res]==[(16,9,9),(24,12,12),(23,11,11),(25,12,12),(16,15,14)]
 return res
def divided(hs,c,raw):
 T=hs[0].context();g,s,r=T.gens();C=T.from_dict({(i,j,0):int(v)for i,j,v in raw});out=[]
 for f in hs[:4]:
  aa=f.to_dict();base=sum(a*g**i*s**j*(c*(s-c))**k for(i,j,k),a in aa.items());assert (base%C).is_zero()
  # Power-side telescoping, not multivariate division.
  z=sum(a*g**i*s**j*sum((r**l*(c*(s-c))**(k-l-1)for l in range(k)),T.constant(0)) for(i,j,k),a in aa.items()if k)
  assert f==base+(r-c*(s-c))*z;out.append(z)
 return C,[*out,hs[4]]
def res(a,b,zero,one):
 # Ordinary Euclid over the assigned finite extension. No library multivariate resultant in s.
 if a.is_zero()or b.is_zero():return zero
 m,n=a.degree(),b.degree()
 if not n:return b[0]**m
 if m<n:return (-1)**(m*n)*res(b,a,zero,one)
 r=a%b
 if r.is_zero():return zero
 return (-1)**(m*n)*b.leading_coefficient()**(m-r.degree())*res(b,r,zero,one)
def run():
 H=source();print('43 integer rooted-word sections, independent physical Legendre interpolation and exact lex descent reconstruct the five whole symmetric inputs')
 for rec in json.loads((D/'controls.json').read_text()):
  c=rec['c'];C,hs=divided(H,c,rec['C'])
  for data in rec['places']:
   p=data['p'];M=FC.get(('g','S','P'),p);ff=lambda w:M.from_dict({k:int(v)%p for k,v in w.to_dict().items()})
   L=[ff(h)for h in hs];CM=ff(C);assert CM.degrees()==(3,3,0);K=Field(p,2,'e');U=FP(K);e=K.gen()
   def table(poly):
    aa=poly.to_dict();m,n=poly.degrees()[:2];return [[int(aa.get((i,j,0),0))for i in range(m+1)]for j in range(n+1)]
   aa=table(CM);ac=[F(l,p)for l in aa];aext=[U(l)for l in aa];counts=[]
   for k,b in enumerate(L[1:]):
    z=L[0].resultant(b,2);m,n=z.degrees()[:2];assert [m,n]==data['inners'][k];zz=table(z);zr=[F(l,p)for l in zz];zzext=[U(l)for l in zz];rhs=F(data['rr'][k],p);rhsext=U(data['rr'][k]);bound=3*m+3*n
    for x in range(bound+1):
     if x<p:
      a,b=[F([f(x)for f in lab],p)for lab in (ac,zr)];i,j=a.degree(),b.degree()
      if min(i,j)<0 or (i<3 and j<n):v=0
      else:
       v=int(a.resultant(b))
       if i<3:v*=(-1)**(n*(3-i))*pow(int(b[j]),3-i,p)
       if j<n:v*=pow(int(a[i]),n-j,p)
      assert v%p==int(rhs(x))
     else:
      t=e+x-p;a,b=[U([f(t)for f in lab])for lab in (aext,zzext)];i,j=a.degree(),b.degree()
      if min(i,j)<0 or (i<3 and j<n):v=K(0)
      else:
       v=res(a,b,K(0),K(1))
       if i<3:v*=(-1)**(n*(3-i))*b[j]**(3-i)
       if j<n:v*=a[i]**(n-j)
      assert v==rhsext(t)
    counts.append(bound+1)
   f=F(data['source'],p);r=[F(a,p)for a in data['rr']];assert f.degree()==rec['degree']-rec['ord'] and f[0] and reduce(lambda a,b:a.gcd(b),[f,*r[1:]]).is_one()
   print('c',c,'p',p,'four full projected gamma sections verified at',counts,'distinct field elements; strict gcd one',flush=True)
if __name__=='__main__':run()
