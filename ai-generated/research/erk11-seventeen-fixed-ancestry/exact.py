"""Exact first-prefix obstruction to any width-17 order-eleven extension of
the authenticated Stepanov seed. Rational arithmetic in an 8-term tower."""
from pathlib import Path
from hashlib import sha256
from fractions import Fraction as F
from math import gcd,lcm,prod,factorial
import sys
R=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).resolve().parents[1]
src=(R/'erk10-stepanov-five-opening/stepanov15-source.txt').read_bytes();assert sha256(src).hexdigest()=='72b63e2ea2aaf3a4cf340e65d2ebc8f56e34accce5f36026543260c398ca869f'
N=(0,)*8
def norm(a,d):
 if not any(a):return (N,1)
 g=gcd(d,*a)*(-1 if d<0 else 1);return(tuple(i//g for i in a),d//g)
def rat(n=0,d=1):return norm((n,0,0,0,0,0,0,0),d)
Z=rat();O=rat(1)
def add(a,b):
 v,d=a;w,e=b
 if v==N:return b
 if w==N:return a
 g=gcd(d,e);return norm([x*(e//g)+y*(d//g)for x,y in zip(v,w)],(d//g)*e)
def neg(a):return tuple(-x for x in a[0]),a[1]
def mul(a,b):
 v,d=a;w,e=b
 if v==N or w==N:return Z
 if a==O:return b
 if b==O:return a
 t=[0]*8
 for i,x in enumerate(v):
  if not x:continue
  for j,y in enumerate(w):
   if not y:continue
   c=x*y;l=i&j;k=i^j
   if l&1:c*=3
   if l&2:c*=7
   if l&4:t[k]+=147*c;t[k^2]+=(294 if k&2 else 42)*c
   else:t[k]+=c
 return norm(t,d*e)
def inv(a):
 v,d=a
 if not any(v[1:]):return rat(d,v[0])
 bit=4 if any(v[4:]) else 2 if any(v[2:]) else 1
 conj=tuple((-x if (i&bit) else x)for i,x in enumerate(v)),d
 vv=mul(a,conj);assert not any(vv[0][bit:])
 return mul(conj,inv(vv))
def dot(v,w):
 s=Z
 for x,y in zip(v,w):s=add(s,mul(x,y))
 return s
def decode(q):
 a,b,c,d,e,f,g,h,k=map(int,q.split());return norm((63*a,63*b,63*c,63*d,3*e,-2*f+7*h,3*g,f-2*h),63*k)
rows=[decode(q)for q in src.splitlines()];assert len(rows)==135
A=[rows[30+i*(i-1)//2:30+i*(i+1)//2]for i in range(15)]
T=[()];ns=[1]
def gen(n,i,lim):
 if not n:yield ();return
 for j in range(i,lim):
  if ns[j]>n:break
  for tail in gen(n-ns[j],j,lim):yield (j,)+tail
for n in range(2,10):
 l=len(T);tt=list(gen(n-1,0,l));T+=tt;ns +=[n]*len(tt)
Fh=[];Eh=[]
for t,n in zip(T,ns):
 v=[O]*15
 for j in t:v=[mul(x,y)for x,y in zip(v,Eh[j])]
 Fh.append(v);Eh.append([mul(rat(n),dot(row,v))for row in A])
def ranks(j,q,k,mono=False):
 bb={};ecount=0;first=None;free=[];basisids=[]
 for i,(n,row) in enumerate(zip(ns,Fh)):
  if n>q:break
  target=[rat(int(n==d))for d in range(1,q+1)]if mono else [rat(factorial(n-1),factorial(n+k))]
  v=row[:j]+target
  for h,a in sorted(bb.items()):
   if v[h]!=Z:
    c=neg(v[h]);v=[add(x,mul(c,y))for x,y in zip(v,a)]
  h=next((h for h,x in enumerate(v)if x!=Z),None)
  if h is not None:
   ec=inv(v[h]);bb[h]=[mul(ec,x)for x in v];basisids.append(i)
   if h>=j and first is None:first=(i,h)
 rank=sum(1 for h in bb if h<j)
 return rank,len(bb),first,basisids
if __name__=='__main__':
 for j in range(7,16):
  k=17-j;q=11-k
  print('j,k,q,rooted and augmented ranks,first augmentation pivot,independent tree ids (0-based canonical):',j,k,q,*ranks(j,q,k),flush=True)
 print('first 11 sites, size-5 polynomial decoder augmented by all five models:',ranks(11,5,6,True),flush=True)
