"""Independently split all actual clocks and compute literal cardinal moment/quotient tests on individual physical nodes."""
from pathlib import Path
import json,gzip,sys
from fractions import Fraction
from math import comb,factorial
from itertools import combinations
from functools import lru_cache
from flint import nmod_poly as NP,fq_default_ctx as FK,fq_default_poly_ctx as FP
P=Path(__file__).resolve().parents[2]/'research'
par=json.loads((P/'sdirk-nine-seven-edge-third-regular-one-parameter/parameter.json').read_text())
def small(f,p,q):
 def c(x):v=Fraction(x);return v.numerator*pow(v.denominator,-1,p)%p
 return NP([sum(c(x)*pow(q,k,p)for k,x in enumerate(a))%p for a in f],p)
def U(p,q,j,fac):
 n=fac.degree();K=FK(p,4*n,'a',fq_type='FQ_NMOD');C=FP(K);Z=K(0);O=K(1);inv=lambda x:O/x
 def roots(a):
  rs=C(a).roots();return [r for r,e in rs]
 def val(aa,x):
  z=Z
  for a in reversed(aa):z=z*x+int(a)
  return z
 def rref(a):
  a=[list(x)for x in a];i=0;js=[]
  for k in range(len(a[0])):
   it=next((r for r in range(i,len(a))if a[r][k]!=Z),None)
   if it is None:continue
   a[i],a[it]=a[it],a[i];v=inv(a[i][k]);a[i]=[h*v for h in a[i]]
   for r in range(len(a)):
    if r!=i and a[r][k]!=Z:
     v=a[r][k];a[r]=[u-v*t for u,t in zip(a[r],a[i])]
   i+=1;js.append(k)
   if i==len(a):break
  return a,js
 def sul(a,b):
  m,ix=rref([list(x)+list(y)for x,y in zip(a,b)]);l=len(a);assert ix[:l]==list(range(l));return [v[l:]for v in m[:l]]
 def null(a):
  m,piv=rref(a);out=[]
  for j in range(len(a[0])):
   if j not in piv:
    v=[O if i==j else Z for i in range(len(a[0]))]
    for i,k in enumerate(piv):v[k]=-m[i][j]
    out.append(v)
  return out
 def mull(m,x):return [sum((u*v for u,v in zip(r,x)),Z)for r in m]
 def det(m):
  a=[list(l)for l in m];s=O
  for i in range(len(a)):
   k=next((j for j in range(i,len(a))if a[j][i]!=Z),None)
   if k is None:return Z
   if i!=k:a[i],a[k]=a[k],a[i];s=-s
   s*=a[i][i];u=inv(a[i][i])
   for j in range(i+1,len(a)):
    z=a[j][i]*u;a[j]=[x-z*y for x,y in zip(a[j],a[i])]
  return s
 wc=roots([K(int(z))for z in fac]);assert len(wc)==n;w=wc[0];T=(7*q+2)%p
 @lru_cache(None)
 def mu(n,i):return K(sum(comb(n,j)*comb(i,k)*(-1)**(n+i-j-k)*factorial(k)*pow(factorial(j+k+1),-1,p)*pow(T,j+k,p)for j in range(n+1)for k in range(i+1))%p)
 pp=val(small(par['product_num'],p,q),w)/val(small(par['product_den'],p,q),w);s=6-w;D=1+w*pp/4;B=16*D/((4-w)*pp-4*(w*w-6*w+4));c=K(3*q)
 f=roots([B-1,K(-2),O]);g=roots([pp,-s,O]);assert len(f)==len(g)==2
 hs=[Z,*f,*g,c];es=[O,B,B,D,D];mm=[[h**i for h in hs]+[Z]for i in range(5)]+[[h**i*e for h,e in zip(hs,es)]+[Z,c**i]for i in range(2)];wt=[r[0]for r in sul(mm,[[mu(4,i)]for i in range(5)]+[[Z],[Z]])];E=wt[6]/wt[5];es.append(E);m0=list(zip(hs,es))
 tri=[(i,0)for i in range(4)]+[(0,1),(1,1)];fou=[(i,0)for i in range(5)]+[(i,1)for i in range(3)]+[(0,2)];phi=[(0,0),(1,0),(2,0),(0,1)];unit=[[O if i==j else Z for j in range(4)]for i in range(4)];ij=list(combinations(range(4),2))
 def ev(pt,ms):return [pt[0]**i*pt[1]**j for i,j in ms]
 def moments(ms,n):return [[mu(n,j+k)if l+t==0 else Z for k,t in phi]for j,l in ms]
 def wedge(pt,tt):return [det([pt,tt,unit[j],unit[k]])for j,k in ij]
 def G(v):return v[0]*v[5]-v[1]*v[4]+v[2]*v[3]
 E6=[ev(pt,tri)for pt in m0];T6=sul(list(zip(*E6)),moments(tri,3));M=[wedge(ev(pt,phi),tt)for pt,tt in zip(m0,T6)]
 # Directly normalize at the genuine physical z01 (different from the generic z23 normalization).
 ar,js=rref([r[1:]+[-r[0]]for r in M]);assert 5 not in js and len(js)==4;free=next(k for k in range(5)if k not in js)
 off=[O]+[Z]*5;vec=[Z]*6;vec[1+free]=O
 for i,k in enumerate(js):off[1+k]=ar[i][-1];vec[1+k]=-ar[i][free]
 assert all(v==Z for v in mull(M,off)+mull(M,vec));a,b=G(vec),G(off);l=G([x+y for x,y in zip(vec,off)])-a-b
 pars=roots([b,l,a]);at_infty=int(a==Z);assert len(pars)+at_infty==2
 # If a=0 the sole homogeneous direction of this normalization is the forbidden z01=0 point.
 res=[]
 for t in pars:
  z=[x+y*t for x,y in zip(off,vec)];assert G(z)==Z;u=roots([z[3],-z[1],O]);assert len(u)==2
  pts=m0+[(v,z[2]*v-z[4])for v in u];unique=[]
  for pt in pts:
   if pt not in unique:unique.append(pt)
  if len(unique)==7:
   M4=[ev(pt,fou)for pt in unique];K2=null(M4);assert len(K2)==2;ws=[mull(zip(*moments(fou,2)),v)for v in K2];assert det([[a[0],a[1]]for a in ws])!=Z
   s5=det([[a[0],a[2]]for a in ws])/det([[a[0],a[1]]for a in ws]);p5=det([[a[1],a[2]]for a in ws])/det([[a[0],a[1]]for a in ws])
   assert all(a[3]==Z for a in ws);uv=roots([p5,-s5,O]);assert len(uv)==2;live=unique+[(v,Z)for v in uv];six=[(i,j)for j in range(4)for i in range(7-2*j)];ev6=[ev(pt,six)for pt in live];kv=null(ev6)
   wit=next((h for h in kv if sum((z*mu(2,i)for z,(i,l)in zip(h,six)if not l),Z)!=Z),None);assert wit is not None
   res.append('pooled-nine-annihilator')
  else:
   assert len(unique)==8;M4=[ev(pt,fou)for pt in pts];piv=rref(M4)[1];assert len(piv)==8
   KT=null(M4);assert len(KT)==1;W=mull(zip(*moments(fou,2)),KT[0]);V=[fou[i]for i in piv];read=sul(list(zip(*[ev(pt,V)for pt in pts])),moments(V,2))
   # Any second member of the fifth plane must lie in the nullspace of these four-coordinate determinants.
   KK=[[det([ev(pt,phi),r,W,k])for k in unit] for pt,r in zip(pts,read)]
   assert len(rref(KK)[1])==3 and any(x!=Z for x in W)and all(x==Z for x in mull(KK,W));res.append('quotient-three')
 if at_infty:res.append('z01-infinity')
 return sorted(res)
def run(p,q,inds):
 out0=[]
 from inputs import poles
 pols=poles()
 for j in inds:
  a=small(pols[j],p,q);out=[]
  for f,e in a.factor()[1]:
   assert e==1;out.append((f.degree(),U(p,q,j,f)))
  out0.append((j,sorted(out)))
 return out0
