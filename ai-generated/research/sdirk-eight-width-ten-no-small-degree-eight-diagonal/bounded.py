"""All modular associates of every possible bounded minimal polynomial, in either orientation."""
from ioexact import *
from flint import nmod_poly as F, fmpz_poly as Z
from math import gcd
import numpy as np
H=32767;K=8
def smallparts(p):
 c=F(projected(p)[2],p);t=next(i for i,x in enumerate(c)if x);c=F(list(map(int,c))[t:],p);X=F([0,1],p)
 # Distinct-degree splitting, without a factorization of the large residual.
 rem=c;parts=[]
 for i in range(1,K+1):
  if rem.is_one():break
  h=rem.gcd(X.pow_mod(p**i,rem)-X)
  if h.is_one():continue
  for a,m in h.factor()[1]:
   assert m==1 and a.degree()==i
   q,r=divmod(rem,a);assert r.is_zero();s=0
   while r.is_zero():rem=q;s+=1;q,r=divmod(rem,a)
   parts.append((a,s))
 return sorted(parts,key=lambda v:(v[0].degree(),list(map(int,v[0]))))
def ds(p,part):
 out=[[F([1],p)]]+[[]for _ in range(K)]
 for h,m in part:
  n=h.degree();powers=[h**i for i in range(min(m,K//n)+1)];out=[[t*powers[j]for j in range(min(m,i//n)+1)for t in out[i-j*n]]for i in range(K+1)]
 return out
def run(anchor=0):
 # anchor=0 uses first prime, all positive leading coefficients; anchor=1 uses second prime and
 # positive constant coefficient. The latter is allowed to reverse primitive sign at the end.
 p,q=(PRIMES if anchor==0 else PRIMES[::-1]);subs=ds(p,smallparts(p));cc=F(projected(q)[2],q)
 result=[];report=[]
 for n,ss in enumerate(subs[1:],1):
  primitive=0;lift=0;across=0
  for h in ss:
   t=list(map(int,h));v=(1 if anchor==0 else pow(t[0],-1,p));v=[x*v%p for x in t];leads=np.arange(1,H+1,dtype=np.int64)
   for j in (v[:-1]if anchor==0 else v[1:]):
    residue=leads*j%p;leads=leads[(residue<=H)|(residue>=p-H)]
    if not len(leads):break
   lift+=len(leads)
   if not len(leads):continue
   rows=leads[:,None]*np.array(v,dtype=np.int64)%p;rows=np.where(2*rows>p,rows-p,rows)
   for arr in rows.tolist():
    assert arr[0]and arr[-1]and max(map(abs,arr))<=H
    if gcd(*arr)!=1:continue
    if arr[-1]<0:arr=[-x for x in arr]
    primitive+=1
    if (cc%F(arr,q)).is_zero():result.append(arr);across+=1
  report.append((len(ss),lift,primitive,across))
 f=Z([-1,6]);expect=[list(map(int,f**k))for k in range(1,6)];assert result==expect
 print('anchor',('positive leading','positive constant')[anchor],'first-place modular divisors / all associates / primitive / second-place, by degree',report,flush=True);print('complete remaining normalized integer polynomials',result,flush=True);return result
