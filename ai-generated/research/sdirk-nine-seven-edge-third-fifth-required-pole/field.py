"""Exact Q(q)[w] field arithmetic for certificates, cancelling only factors that divide in the ORIGINAL ring."""
from pathlib import Path
from flint import fmpq_poly as FP,fmpq as Q,nmod_poly as NP
from itertools import product
from functools import lru_cache
import gzip,json,time
from bridge import o,load,base,qclass,A,PARENT
p=1000723403;qbar=81841603;QQ=FP(o.d0);C=o.C;red=o.red;one=o.one
zp=NP([],p);op=NP([1],p)
polys=[];mods=[];ws=[];anames={};dindex={};cache={}
def pack(F):
 return C.from_dict({(j,i):v for i,r in enumerate(F)for j,v in enumerate(r)if v})
def unpack(poly):
 if not poly:return []
 d=poly.degrees()[1];arr=[[Q(0)]*8 for i in range(d+1)]
 for (j,i),x in poly.to_dict().items():arr[i][j]=x
 return [FP(t)for t in arr]
def mp(num):
 a={}
 for (j,i),v in num.to_dict().items():a[i]=(a.get(i,0)+int(v.p)*pow(int(v.q),-1,p)*pow(qbar,j,p))%p
 return NP([a.get(i,0)for i in range(max(a,default=-1)+1)],p)
def pkey(a):return tuple(map(tuple,a))
def setup():
 ext,keys,pr=load()
 for f in ext['poles']:
  h=pack([FP([Q(y)for y in a])for a in f]);polys.append(h);mods.append(mp(h));ws.append(unpack(h))
 for j in range(len(keys)):
  sc=tuple((i,p[j])for i,p in enumerate(pr)if p[j]);h,_=multfact(sc)
  dindex[tuple(h.to_dict().items())]=sc
 return ext
def dec(h):
 # Remove the field constant in the leading w coefficient, then use a preverified monic factor decomposition.
 k=tuple(h.to_dict().items())
 if k in cache:return cache[k]
 a=unpack(h);g,iv,_=a[-1].xgcd(QQ);assert g.is_one();z=pack([iv]);hh=red(h*z)
 f=()if hh==one else dindex[tuple(hh.to_dict().items())];cache[k]=(f,z);return f,z
@lru_cache(None)
def multfact(f):
 a=one;v=op
 for j,e in f:
  a=red(a*red(polys[j]**e));v=v*mods[j]**e
 return a,v
def quo(n,j):
 # Monicity permits division by leading one; no modular inference controls the answer.
 f=unpack(n);g=ws[j];L=len(f)-len(g)
 if L<0:return None
 t=[FP()for _ in range(L+1)]
 for i in range(L,-1,-1):
  c=f[i+len(g)-1];t[i]=c
  if c:
   for k,gg in enumerate(g[:-1]):f[i+k]-=(c*gg)%QQ
 return None if any(f[:len(g)-1])else pack(t)
class X:
 __slots__=('n','m','f')
 def __init__(self,a=0):
  if isinstance(a,X):self.n,self.m,self.f=a.n,a.m,a.f;return
  self.n=C.constant(a);self.m=mp(self.n);self.f=()
 @classmethod
 def make(cls,n,m,f,normalize=True):
  r=object.__new__(cls)
  if not n:r.n,r.m,r.f=o.zero,zp,();return r
  if normalize:
   dd=[]
   for j,e in f:
    while e:
     v,rem=divmod(m,mods[j])
     if rem:break
     nn=quo(n,j)
     if nn is None:break
     n,m,e=nn,v,e-1
    if e:dd.append((j,e))
   f=tuple(dd)
  r.n,r.m,r.f=n,m,f;return r
 def __bool__(self):return bool(self.n)
 def __neg__(self):return X.make(-self.n,-self.m,self.f,False)
 def __add__(self,y):
  y=X(y)
  if not self:return y
  if not y:return self
  a,b=dict(self.f),dict(y.f);ff=tuple((j,max(a.get(j,0),b.get(j,0)))for j in sorted(a.keys()|b.keys()))
  d,e=multfact(tuple((j,k-a.get(j,0))for j,k in ff if k>a.get(j,0)));g,h=multfact(tuple((j,k-b.get(j,0))for j,k in ff if k>b.get(j,0)))
  return X.make(red(self.n*d+y.n*g),self.m*e+y.m*h,ff)
 __radd__=__add__
 def __sub__(self,y):return self+-X(y)
 def __rsub__(self,y):return X(y)+(-self)
 def __mul__(self,y):
  y=X(y)
  if not self or not y:return X(0)
  f=dict(self.f)
  for i,e in y.f:f[i]=f.get(i,0)+e
  return X.make(red(self.n*y.n),self.m*y.m,tuple(sorted(f.items())))
 __rmul__=__mul__
 def __pow__(self,n):
  if n==0:return X(1)
  if n==1:return self
  if n%2:return self**(n-1)*self
  a=self**(n//2);return a*a
 def __eq__(self,y):return not(self-X(y))
def cv(H):
 n=H.n;f={}
 for j,k in H.f.items():
  ff,u0=dec(o.atoms[j]);n=red(n*u0**k)
  for t,a in ff:f[t]=f.get(t,0)+a*k
 return X.make(n,mp(n),tuple(sorted(f.items())))
def dets(rows,Z):
 inds=((0,1,2,3,4,8),(0,1,2,3,5,8),(0,1,2,3,4,9),(0,1,2,4,5,8),(0,1,3,4,5,8));t0=time.perf_counter()
 @lru_cache(None)
 def det(rr,cc):
  if not rr:return Z(1)
  if len(rr)==1:return rows[rr[0]][cc[0]]
  _,i=min((sum(bool(rows[r][c])for c in cc),i)for i,r in enumerate(rr));r=rr[i];left=rr[:i]+rr[i+1:];v=Z(0)
  for j,c in enumerate(cc):
   h=rows[r][c]
   if h:
    d=det(left,cc[:j]+cc[j+1:])
    v=v+(d*h if(i+j)%2==0 else -(d*h))
  return v
 for h in inds:
  yield det(tuple(h),tuple(range(6)))
def original():
 ext=setup();v,a,nu,mod=base();pa=[tuple(cv(z)for z in g)for g in a];s,t=[cv(z)for z in mod];Z=qclass((s,t),X)
 def vec(z):return Z(cv(o.rat(z[0])),cv(o.rat(z[1])))
 sx,px,eta,th=[vec(z)for z in ext['fourth'][0]];pts=[tuple(Z(h)for h in g)for g in pa]+[(sx,px,th,eta)];T=[[vec(z)for z in r]for r in ext['t5']]
 modes=[(i,0)for i in range(5)]+[(i,1)for i in range(3)]+[(0,2)]
 rows,_=o.matrices(Z,lambda n,i:Z(cv(nu(n,i))),pts,modes,2,known=T)
 return rows,Z
