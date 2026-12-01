from original import *
from math import comb,isqrt,factorial
from flint import nmod_poly as F
def uni(f):
 w=f.to_dict();assert all(not j for i,j in w)
 return Z([int(w.get((i,0),0))for i in range(f.degrees()[0]+1)])
def axis(w,a):
 B=ZZ.get(('g','r'));d=defaultdict(int)
 for(i,j,k),c in w.to_dict().items():
  for l in range(j+1):d[int(i),l+int(k)]+=int(c)*comb(int(j),l)*a**(int(j)-l+int(k))
 return B.from_dict(dict(d))
def canon(f):return f//(f.content()if f.leading_coefficient()>0 else -f.content())
def irreduc(f):
 deg=f.degree();mask=(1<<(deg+1))-1;used=[]
 for p in range(11,5000):
  if any(p%i==0 for i in range(2,isqrt(p)+1)):continue
  z=F(list(map(int,f)),p)
  if z.degree()!=deg or not z.gcd(z.derivative()).is_one():continue
  bits=1;fac=z.factor()[1]
  for t,n in fac:assert n==1;bits|=bits<<t.degree()
  if mask&bits!=mask:used.append(p);mask&=bits
  if mask==1+(1<<deg):return used
 raise AssertionError('no complete original irreducibility-degree proof')
def from_resultant(f,ax):
 facts=f.factor()[1];ret={};nz=0
 for q,m in facts:
  q=canon(q)
  if q==Z([0,1]):nz=m;continue
  assert m==1;ret[q.degree()]=q
 assert (nz,sorted(ret))==((24,[79,575])if ax==0 else(78,[87,705]));return ret
def fields(w,ax):
 a,b=[axis(t,ax)for t in w[:2]];f=canon(uni(a.resultant(b,1)));print('original axis, primitive determinant degree / origin',ax,f.degree(),next(i for i,c in enumerate(f)if c),flush=True)
 ret=from_resultant(f,ax)
 for d,q in sorted(ret.items()):print('original irreducible factor',ax,d,'complete modular subset-degree sieve',irreduc(q),'sha',hashlib.sha256(repr(list(map(int,q))).encode()).hexdigest(),flush=True)
 return ret
def sign(f):
 return (f>0)-(f<0)
def number_real(q):
 from real import real
 z=real(list(map(int,q)));return [[v[0][1] for v in part]for part in z],max(k for part in z for _,k in part)
def from_ordered(ax):
 import literal as l
 U=C.from_dict(l.lf.ld.literal());V=C.from_dict(l.alt.literal())
 def one(f):
  a=defaultdict(int)
  for(i,j,k),c in f.to_dict().items():a[int(i),int(k)]+=int(c)*ax**int(j)
  z=ZZ.get(('g','r')).from_dict(dict(a));m,n=z.degrees();return[Z([int(a.get((i,k),0))for i in range(m+1)])for k in range(n+1)]
 A,B=[one(x)for x in (U,V)];m,n=len(A)-1,len(B)-1;cap=max(t.degree()for t in A)*n+max(t.degree()for t in B)*m
 def padded(a,b):
  i,j=a.degree(),b.degree()
  if i<0 or j<0 or (i<m and j<n):return 0
  z=int(a.resultant(b))
  return z*int(a.leading_coefficient())**(n-j)if i==m else(-1)**(n*(m-i))*int(b.leading_coefficient())**(m-i)*z
 vals=[padded(Z([u(k)for u in A]),Z([v(k)for v in B]))for k in range(cap+2)];last=vals.pop();ds=[]
 for j in range(cap+1):
  q,r=divmod(vals[0],factorial(j));assert not r;ds.append(q);vals=[y-x for x,y in zip(vals,vals[1:])]
 x=Z([0,1]);z=Z([])
 for j,c in reversed(list(enumerate(ds))):z=z*(x-j)+c
 assert z(cap+1)==last;z=canon(z);print('literal-ordered padded integer interpolation',ax,'bound',cap,'result',z.degree(),flush=True);return from_resultant(z,ax)
