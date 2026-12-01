"""All joint projective pair fibres above the eight nonlinear diagonal factors."""
from pathlib import Path
import sys, json
D=Path(__file__).resolve().parent
SIX=D.parent/'sdirk-eight-width-ten-six-projective-residue-obstructions';sys.path.insert(0,str(SIX))
from necessary import so,ZZ
from six import P as p, F, make,alltests,get,projected,reduce
from flint import fq_default_poly_ctx as KP,fmpz_poly as Z
from collections import defaultdict
from itertools import combinations
from math import comb,gcd
def moduli():
 hs=get()[1];z=F(projected(p)[2],p)
 for t in hs:z=z.gcd(t)
 a=next(i for i,v in enumerate(z)if v);fs=sorted(z.right_shift(a).factor()[1],key=lambda k:k[0].degree());assert [h.degree()for h,m in fs]==[1,2,4,6,7,12,15,20,23];return [k for k,m in fs[1:]]
def trim(x):
 while x and x[-1].is_zero():x.pop()
 return x
def resultant(a,b,K,m,n):
 d,e=a.degree(),b.degree()
 if d<0 or e<0 or(d<m and e<n):return K(0)
 v=K(1)
 if d<m:v*=(-1)**((m-d)*n)*b[e]**(m-d)
 if e<n:v*=a[d]**(n-e)
 while e>0:
  r=a%b;k=r.degree()
  if k<0:return K(0)
  v*=(-1)**(d*e)*b[e]**(d-k);a,b=b,r;d,e=e,k
 return v*b[0]**d
def interpolate(x0,vals,P,K):
 v=list(vals);r=P.zero();w=P.one();x=P.gen();inv=1
 for j in range(len(vals)):
  r+=w*(v[0]*inv);w*=x-(j+x0);v=[t-s for s,t in zip(v,v[1:])];inv=inv*pow(j+1,-1,p)%p
 return r
def split(A,B,f):
 # f is squarefree. Every failed leading pivot splits the entire quotient; no component is discarded.
 A=trim([t%f for t in A]);B=trim([t%f for t in B])
 while B:
  e,iv,_=B[-1].xgcd(f)
  if not e.is_one():
   assert 0<e.degree()<f.degree()
   yield from split(A,B,e);yield from split(A,B,f//e);return
  B=[(x*iv)%f for x in B];v=A[:]
  while len(v)>=len(B):
   j=len(v)-len(B);c=v[-1]
   for i in range(len(B)-1):v[i+j]=(v[i+j]-c*B[i])%f
   v.pop()
  A,B=B,trim(v)
 yield f,A
def section(W,h,reverse):
 K=so.oldf.openfield(h,p);g=so.oldf.coord(K,h,p);P=KP(K);pw=[g**i for i in range(90)];l=[]
 for name,w0 in W:
  d=w0.to_dict();group=defaultdict(list)
  for(i,j,k),v in d.items():group[(int(k),int(j))if reverse else(int(j),int(k))].append((int(i),int(v)))
  w={}
  for k,c in group.items():
   u=[0]*(max(i for i,z in c)+1)
   for i,z in c:u[i]=z%p
   wr=F(u,p)%h;w[k]=sum((pw[i]*int(z)for i,z in enumerate(wr)),K(0))
  n=max(int(j+k)for i,j,k in d);m=max(k for j,k in w);a=trim([P([w.get((j,k),K(0))for j in range(max((j for j,k0 in w if k==k0),default=-1)+1)])for k in range(m+1)])
  l.append((name,a,n,P([w.get((j,n-j),K(0))for j in range(n+1)])))
 h0=reduce(lambda x,y:x.gcd(y),[q[-1]for q in l]);point=all(q[-1].degree()<q[-2]for q in l);A,B=l[0][1],l[1][1];m,n=len(A)-1,len(B)-1
 def at(a):
  t,v=[P([z(a)for z in ll])for ll in(A,B)];return resultant(t,v,K,m,n)
 x0=91 if reverse else 0;z=interpolate(x0,[at(x0+i)for i in range(271)],P,K);assert not z.is_zero()and all(z(j)==at(j)for j in range(400,405))
 fr=reduce(lambda a,b:a*b,[a for a,m in z.factor_squarefree()[1]],P.one());live=list(split(A,B,fr));assert sum(y.degree()for y,g0 in live)==fr.degree()
 for name,ys,n,top in l[2:]:
  ll=[]
  for y,r in live:
   for v,b in split(r,ys,y):
    assert b
    if len(b)>1:ll.append((v,b))
  live=ll
 # Return actual field, gamma and coordinate ring(s), not merely independent projection factors.
 return K,g,P,live,h0,point,z.degree()
