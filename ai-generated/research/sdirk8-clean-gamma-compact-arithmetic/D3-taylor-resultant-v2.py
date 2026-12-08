#!/usr/bin/env python3
"""One exact D3 resultant in a bounded Taylor ring, no D2 construction.

At base g=1 all degree-17,...,0 Euclidean leads are units. The
coefficient ring is F_1031[t]/t^15781, with g=1+t. Every inverse and
division identity is checked in this ring. The global Sylvester degree
cap is 18*410+200*42=15780, so the recovered coefficient polynomial is
the full resultant, not a sampled approximation.
"""
import sys,time,hashlib,json,resource,runpy,ctypes as ct
from pathlib import Path
import numpy as np
P=1031;U=559;CAP=15781;start=time.monotonic()
if 'first_data' not in globals():
 sp=Path(__file__).with_name('singular-r-support.py')
 mp=Path(__file__).with_name('small-minor-bidegree.py')
 fp=Path(__file__).with_name('first-minor-remainder.py')
 for p,h in [(sp,'4412a4dc0f196f77a3d331512217769768a832b64cbeb50d2842678e1349b11c'),
             (mp,'6e67a60a1bb2a388d889d0e5532a87f9d887b73a11eb7654bc60c09e964dc924'),
             (fp,'b1096b23000a9ddc5d6e56b9203ffa89b1a4c7c8b6d7269961e43883bc443781')]:
  assert hashlib.sha256(p.read_bytes()).hexdigest()==h
 saved=sys.argv[:];sys.argv=[x for x in sys.argv if x!='--emit']
 support_data=runpy.run_path(str(sp))
 defs,marker,_=mp.read_text().partition('\nout=[]\nfor i in (3,2):');assert marker
 minor_data={'support_data':support_data};exec(compile(defs,str(mp),'exec'),minor_data)
 first_data={'minor_data':minor_data};exec(compile(fp.read_text(),str(fp),'exec'),first_data)
 sys.argv=saved
assert hashlib.sha256(first_data['b']).hexdigest()=='23bae9b795cb4db6a95e12067ee30facaed684ccbb9c7aaf29a3face22bf8c13'
assert first_data['e']==183 and first_data['D'].degree()==(410,200)
S=first_data['S'];r=first_data['r'];L=S[-1];F=first_data['f']
assert len(S)==19 and len(r)==18 and len(L)==43
if 'gmp_source' not in globals():gmp_source=Path(__file__).with_name('taylor-basepoint-pilot.py').read_text()
assert hashlib.sha256(gmp_source.encode()).hexdigest()=='366152ac5712dc2f51134ddcde5c1f598af664ce592883515cb40b2901fc0c34'
a=gmp_source.index('class MPZ(');b=gmp_source.index('\nmeasure=[]')
gmp_defs=gmp_source[a:b].replace('mul=lib.__gmpz_mul;mul.argtypes=[Z,Z,Z];mul.restype=None',
 'mpz_mul=lib.__gmpz_mul;mpz_mul.argtypes=[Z,Z,Z];mpz_mul.restype=None').replace(
 'mul(ct.byref(z),ct.byref(x),ct.byref(y))','mpz_mul(ct.byref(z),ct.byref(x),ct.byref(y))')
assert 'mpz_mul(ct.byref(z)' in gmp_defs
exec(compile(gmp_defs,'pinned-gmp-convolution','exec'))
zero=np.zeros(0,dtype=np.uint64);one=np.array([1],dtype=np.uint64)
def trim(a):
 k=len(a)
 while k and a[k-1]==0:k-=1
 return a[:k]
def const(a):return trim(np.array([a%P],dtype=np.uint64))
def add(a,b):
 n=max(len(a),len(b));r=np.zeros(n,dtype=np.uint64);r[:len(a)]=a
 r[:len(b)]=(r[:len(b)]+b)%P
 return trim(r)
def sub(a,b):
 n=max(len(a),len(b));r=np.zeros(n,dtype=np.uint64);r[:len(a)]=a
 r[:len(b)]=(r[:len(b)]+P-b)%P
 return trim(r)
def scale(a,k):return trim(a*(int(k)%P)%P)
def eq(a,b):return np.array_equal(a,b)
def mul(a,b,cap=CAP):
 if not len(a)or not len(b):return zero
 if len(a)==1:return scale(b,a[0])[:cap]
 if len(b)==1:return scale(a,b[0])[:cap]
 if min(len(a),len(b))<32:
  z=first_data['mul'](a,b)
 else:z=gmp_conv(a,b)
 return trim(z[:cap])
def power(a,n):
 z=one
 while n:
  if n&1:z=mul(z,a)
  n>>=1
  if n:a=mul(a,a)
 return z
def inverse(a):
 assert len(a)and a[0]
 x=const(pow(int(a[0]),-1,P));k=1
 while k<CAP:
  m=min(2*k,CAP)
  x=mul(x,sub(const(2),mul(a[:m],x,m)),m);k=m
 assert eq(mul(a,x),one)
 return x
def digest(a):return hashlib.sha256(a.astype('<u8',copy=False).tobytes()).hexdigest()
shift_powers={}
def taylor(a,c):
 if c not in shift_powers:
  powers={1:np.array([c%P,1],dtype=np.uint64)};k=1
  while k*2<CAP:
   powers[k*2]=mul(powers[k],powers[k]);k*=2
  shift_powers[c]=powers
 powers=shift_powers[c]
 def go(a):
  a=trim(a)
  if len(a)<=24:
   z=zero
   for w in a[::-1]:
    z=add(scale(z,c),np.concatenate((zero if not len(z)else np.array([0],dtype=np.uint64),z)))
    z=add(z,const(int(w)))
   return z
  k=1<<((len(a)-1).bit_length()-1)
  return add(go(a[:k]),mul(powers[k],go(a[k:])))
 out=go(a);assert len(out)<=len(a)
 return out
# A second exact inverse translation checks every input polynomial.
St=[taylor(a,1)for a in S];rt=[taylor(a,1)for a in r]
assert all(eq(taylor(a,-1),b)for a,b in zip(St,S))
assert all(eq(taylor(a,-1),b)for a,b in zip(rt,r))
print('Taylor shift and inverse replay exact','elapsed',round(time.monotonic()-start,3),flush=True)
def polytrim(p):
 while p and not len(p[-1]):p.pop()
 return p
def pget(p,i):return p[i]if 0<=i<len(p)else zero
def pdiv(P0,Q):
 m=len(P0)-1;n=len(Q)-1;assert m>=n>=1
 a=Q[-1];inv=inverse(a)
 R=P0[:];quot=[zero]*(m-n+1)
 for i in range(m,n-1,-1):
  q=mul(pget(R,i),inv);quot[i-n]=q
  assert eq(mul(q,a),R[i])
  R[i]=zero
  for j in range(n):R[i-n+j]=sub(R[i-n+j],mul(q,Q[j]))
 R=polytrim(R);assert len(R)<=n
 # Independent exact coefficient reconstruction, no trusted division.
 for i in range(m+1):
  z=pget(R,i)
  for j,q in enumerate(quot):
   if 0<=i-j<len(Q):z=add(z,mul(q,Q[i-j]))
  assert eq(z,P0[i])
 return polytrim(quot),R,inv
def resultant(P0,Q):
 P0=polytrim(P0[:]);Q=polytrim(Q[:]);z=one;trace=[]
 while len(Q)>1:
  m,n=len(P0)-1,len(Q)-1;lc=Q[-1]
  assert lc[0]
  q,R,inv=pdiv(P0,Q);d=len(R)-1;assert d==n-1
  z=mul(z,power(lc,m-d))
  if (m*n)%2:z=scale(z,-1)
  trace.append(dict(m=m,n=n,r=d,lead=digest(lc),unit=head(lc),
    inverse=digest(inv),quot=[digest(a)for a in q],remainder=[digest(a)for a in R]))
  print('Euclidean',m,n,'->',d,'lead constant',int(lc[0]),'elapsed',round(time.monotonic()-start,3),flush=True)
  P0,Q=Q,R
 assert len(Q)==1 and Q[0][0]
 z=mul(z,power(Q[0],len(P0)-1))
 return z,trace
def head(a):return int(a[0])
# Res(S,L^183 D3)=L^(183*18) Res(S,D3)
# = L^(200-17) Res(S,r). L is a unit in the Taylor ring only.
lt=St[-1];li=inverse(lt)
raw,trace=resultant(St,rt)
delta=183*18-(200-17);assert delta==3111
factor=power(li,delta);result=mul(raw,factor)
assert eq(mul(result,power(lt,delta)),raw)
print('Taylor resultant degree',len(result)-1,'elapsed',round(time.monotonic()-start,3),flush=True)
# Return to g coordinates; exact degree cap includes all coefficients.
Rg=taylor(result,-1);assert eq(taylor(Rg,1),result)
assert len(Rg)<=CAP
# Direct padded Sylvester determinants at independent scalar points.
def ev(a,x):
 z=0
 for v in a[::-1]:z=(z*x+int(v))%P
 return z
def padded(f,h):
 m=len(f)-1;n=len(h)-1;N=m+n
 A=np.zeros((N,N),dtype=np.uint64)
 for i in range(n):A[i,i:i+m+1]=f
 for i in range(m):A[n+i,i:i+n+1]=h
 det=1
 for i in range(N):
  js=np.nonzero(A[i:,i])[0]
  if not len(js):return 0
  j=int(js[0])+i
  if j!=i:A[[i,j]]=A[[j,i]];det=-det
  v=int(A[i,i]);det=det*v%P;iv=pow(v,-1,P)
  if i+1<N:
   factors=(A[i+1:,i]*iv)%P
   A[i+1:,i+1:]=(A[i+1:,i+1:]+P-(factors[:,None]*A[i,i+1:])%P)%P
   A[i+1:,i]=0
 return det
checks=[]
for x in (0,1,2,3,7,19,42,559,1030):
 y=padded([ev(a,x)for a in S],[ev(a,x)for a in F])
 assert y==ev(Rg,x),(x,y,ev(Rg,x))
 checks.append([x,y])
print('Direct padded scalar determinants agree',checks,flush=True)
# The archived nonvertical factors are a comparison test only.
sup=first_data['minor_data']['support_data'] if 'support_data' in first_data['minor_data'] else None
assert sup is not None
controls=Path(sys.argv[2]);reg=controls.parent.parent/'sdirk-eight-depth-nine-source-projective-regular-residue-cuts'/'controls.json'
assert hashlib.sha256(reg.read_bytes()).hexdigest()=='f86abe8448d43c7f82aa090061182eececd9314485902e4b4dcbb9861d486738'
ph=next(a for a in json.loads(reg.read_text())if a['p']==P)['ph']
factors=sorted(set(sup['factors'])|{tuple(a['f'])for a in ph})
Q=one
for f in factors:Q=mul(Q,np.array(f,dtype=np.uint64))
assert len(Q)-1==550
# Exact dividend and remainder, no assumption that all these points
# must remain after legitimate vertical deflation.
gord=next(i for i,x in enumerate(Rg)if x);strict=Rg[gord:]
common=first_data['gcd'](strict,Q)
print('D3 full resultant degree',len(Rg)-1,'g-order',gord,'known nonvertical overlap',len(common)-1,flush=True)
def serial(a):return [int(x)for x in a]
rec=dict(p=P,u=U,base=1,cap=CAP-1,degree=len(Rg)-1,gOrder=gord,
 initialRemainder='23bae9b795cb4db6a95e12067ee30facaed684ccbb9c7aaf29a3face22bf8c13',
 scaleExponent=delta,unitLead=digest(lt),unitInverse=digest(li),trace=trace,
 direct=checks,knownOverlap=serial(common),coeffs=serial(Rg))
b=json.dumps(rec,sort_keys=True,separators=(',',':')).encode()
print('D3 TAYLOR RESULTANT EXACT',hashlib.sha256(b).hexdigest(),'bytes',len(b),
 'elapsed',round(time.monotonic()-start,3),'RSS_KB',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,flush=True)
if '--emit' in sys.argv:print(b.decode())
