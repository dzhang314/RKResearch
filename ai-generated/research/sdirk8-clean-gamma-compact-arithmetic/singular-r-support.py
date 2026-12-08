#!/usr/bin/env python3
"""Low-degree normalized-cofactor support pilot, F_1031, U=559.

No projection of high-degree incidence determinants. Pairwise padded
Sylvester determinants, proved by a degree cap plus exact interpolation.
Only nonzero g and V=0,1,2 removed as known chart guards.
"""
from pathlib import Path
from itertools import combinations,permutations
from math import factorial
import sys,time,hashlib,json,resource
P=1031;U=559;start=time.monotonic()
R=Path(sys.argv[1]);archive=Path(sys.argv[2])
PINS={"PolynomialFourColumnGuard":"b2c374816b305e4b0b1c189a5a40b68edb2656eec9bcc4bc2dfcd073096059a6","SDIRK8CleanOpeningArchiveNormalizedColumns":"dc6ca2af1868e29ae2d0e3edc6926434f39c90315ae49eed0a3a207fd7b83830","SDIRK8CleanOpeningArchiveExteriorPencil":"1e314aece02ccdcaa8480bb784a5430d7fe290742ff17a61278fff0aa1715c85","SDIRK8CleanOpeningArchiveFrontExterior":"2aba0a90c526630bfd5d61489bf17743f14f47ca2978415fec4c4099d94e93e5"}
for k,x in PINS.items():assert hashlib.sha256((R/(k+'.lean')).read_bytes()).hexdigest()==x
assert hashlib.sha256(archive.read_bytes()).hexdigest()=='b077eacc311d0a6de144cacd869f19cd9695b8b905a25d5654ea85a6a9622cf2'
class B:
 __slots__=('d',)
 def __init__(self,d=0):
  if isinstance(d,int):d={(0,0):d}
  self.d={i:a%P for i,a in d.items()if a%P}
 @staticmethod
 def co(a):return a if isinstance(a,B)else B(a)
 def __bool__(a):return bool(a.d)
 def __neg__(a):return B({i:-x for i,x in a.d.items()})
 def __add__(a,b):
  b=B.co(b);d=a.d.copy()
  for i,x in b.d.items():d[i]=d.get(i,0)+x
  return B(d)
 __radd__=__add__
 def __sub__(a,b):return a+-B.co(b)
 def __rsub__(a,b):return B.co(b)+-a
 def __mul__(a,b):
  if isinstance(b,int):return B({i:x*b for i,x in a.d.items()})
  b=B.co(b);d={}
  for (i,j),x in a.d.items():
   for (k,l),y in b.d.items():d[i+k,j+l]=d.get((i+k,j+l),0)+x*y
  return B(d)
 __rmul__=__mul__
 def __pow__(a,n):
  z=B(1)
  while n:
   if n&1:z=z*a
   n>>=1
   if n:a=a*a
  return z
 def degree(a):return tuple(max(i[j]for i in a.d)for j in (0,1))if a else (-1,-1)
 def divV(a,c):
  if not a:return B(0),B(0)
  n=a.degree()[1];q={};rem={}
  for i in set(i for i,j in a.d):
   x=0
   for j in range(n,0,-1):
    x=(a.d.get((i,j),0)+c*x)%P
    if x:q[i,j-1]=x
   x=(a.d.get((i,0),0)+c*x)%P
   if x:rem[i,0]=x
  return B(q),B(rem)
 def deflate(a):
  assert a
  s=min(i for i,j in a.d);a=B({(i-s,j):x for (i,j),x in a.d.items()});cs=[]
  for c in (0,1,2):
   k=0
   while a and a.degree()[1]>0:
    q,b=a.divV(c)
    if b:break
    a=q;k+=1
   cs.append(k)
  return a,[s]+cs
 def atg(a,g):
  m,n=a.degree();p=[1]
  for _ in range(m):p.append(p[-1]*g%P)
  out=[0]*(n+1)
  for(i,j),x in a.d.items():out[j]=(out[j]+x*p[i])%P
  return out
 def serial(a):return[[i,j,x]for(i,j),x in sorted(a.d.items())]
g=B({(1,0):1});v=B({(0,1):1});u=B(U)
pairs=list(combinations(range(4),2))
def wedge(a,b):return[a[i]*b[j]-a[j]*b[i]for i,j in pairs]
def vscale(a,x):return [x*z for z in a]
def head(g,v):return[2*g*g*v*v*(v-1),-2*g*v*(2*v-1)*(v-2),2*(v-1)**2*(v-2)]
def hop(g,h):return[(h[i-1]if i else 0)-g*(h[i]if i<len(h)else 0)for i in range(len(h)+1)]
def W(g,x):return wedge(hop(g,head(g,x)),head(g,x)+[B(0)])
def J(g,x):return vscale(wedge([-g**3,3*g*g,-3*g,B(1)],[g*g*(x-1),g*(3-2*x),x-2,B(0)]),4)
def word(g,w):
 return [[40320//factorial(i+j+1)if w==0 else
   (40320//factorial(i+j+2)-g*(40320//factorial(i+j+1)))if w==2 else
   (i+1)*(40320//factorial(i+j+2))for j in range(4)]for i in range(4)]
def ext(M,a,b):
 return sum(a[k]*b[l]*(M[i][p]*M[j][q]-M[i][q]*M[j][p])
    for k,(i,j)in enumerate(pairs)for l,(p,q)in enumerate(pairs))
def det(m):
 z=B(0)
 for p in permutations(range(len(m))):
  x=B((-1)**sum(a>b for i,a in enumerate(p)for b in p[i+1:]))
  for i,j in enumerate(p):x*=m[i][j]
  z+=x
 return z
def cofs():
 M,C,T=[word(g,w)for w in (0,1,2)]
 def addmat(A,B):return[[a+b for a,b in zip(x,y)]for x,y in zip(A,B)]
 def Y(a,b):
  t=ext(T,a,b)
  return[t,ext(addmat(M,T),a,b)-ext(M,a,b)-t,ext(addmat(C,T),a,b)-ext(C,a,b)-t]
 Wu,Wv,Ju,Jv=W(g,u),W(g,v),J(g,u),J(g,v)
 cols=[Y(Ju,Jv),vscale(Y(Wu,Jv),-1),vscale(Y(Ju,Wv),-1),Y(Wu,Wv)]
 return [(-1)**i*det(list(zip(*(cols[:i]+cols[i+1:]))))for i in range(4)]
raw=cofs();res=[a.deflate()for a in raw];polys=[a for a,_ in res]
print('raw R degrees', [a.degree()for a in raw], 'deflations',[xs for _,xs in res],
      'deflated degrees',[a.degree()for a in polys],'terms',[len(a.d)for a in polys],flush=True)
# Verify exact guard deflation as bivariate identities.
for r,(a,(s,a0,a1,a2)) in zip(raw,res):
 assert (r-g**s*v**a0*(v-1)**a1*(v-2)**a2*a).d=={}
# Small finite univariate operations, ascending coefficients.
def trim(a):
 while a and not a[-1]:a.pop()
 return a
def add(a,b):return trim([( (a[i]if i<len(a)else 0)+(b[i]if i<len(b)else 0))%P for i in range(max(len(a),len(b)))])
def neg(a):return [(-x)%P for x in a]
def mul(a,b):
 if not a or not b:return []
 c=[0]*(len(a)+len(b)-1)
 for i,x in enumerate(a):
  if x:
   for j,y in enumerate(b):c[i+j]+=x*y
 return trim([x%P for x in c])
def sc(a,k):return trim([x*k%P for x in a])
def div(a,b):
 assert b
 a=a[:];q=[0]*max(0,len(a)-len(b)+1);r=pow(b[-1],-1,P)
 for i in range(len(q)-1,-1,-1):
  z=a[i+len(b)-1]*r%P;q[i]=z
  if z:
   for j,y in enumerate(b):a[i+j]=(a[i+j]-z*y)%P
 return trim(q),trim(a)
def monic(a):return sc(a,pow(a[-1],-1,P))if a else []
def gcd(a,b):
 while b:a,b=b,div(a,b)[1]
 return monic(a)
def ev(a,x):
 r=0
 for y in reversed(a):r=(x*r+y)%P
 return r
def radical(a):
 d=trim([i*x%P for i,x in enumerate(a)][1:]);assert len(a)<P
 q,r=div(a,gcd(a,d));assert not r
 return monic(q)
def determinant(A):
 A=[row[:] for row in A];r=1;N=len(A)
 for i in range(N):
  j=next((j for j in range(i,N)if A[j][i]),None)
  if j is None:return 0
  if j!=i:A[i],A[j]=A[j],A[i];r=-r
  z=A[i][i];r=r*z%P;inv=pow(z,-1,P);row=A[i]
  for j in range(i+1,N):
   f=A[j][i]*inv%P
   if f:
    a=A[j]
    for k in range(i+1,N):a[k]=(a[k]-f*row[k])%P
    a[i]=0
 return r
def padded(f,h):
 m=len(f)-1;n=len(h)-1
 # Ascending Sylvester orientation, same zero criterion.
 return determinant([[0]*i+f+[0]*(n-1-i)for i in range(n)]+
                    [[0]*i+h+[0]*(m-1-i)for i in range(m)])
def interpolate(vals):
 # Newton forward-difference interpolation in binomial basis.
 d=vals[:];basis=[1];out=[]
 for j in range(len(vals)):
  out=add(out,sc(basis,d[0]))
  d=[(b-a)%P for a,b in zip(d,d[1:])]
  if j+1<len(vals):basis=sc(mul(basis,[(-j)%P,1]),pow(j+1,-1,P))
 return out
def resultant(a,b):
 d,m=a.degree();e,n=b.degree();cap=d*n+e*m
 if cap>=P-4:return None,cap
 vals=[padded(a.atg(x),b.atg(x))for x in range(cap+1)]
 q=interpolate(vals);assert all(ev(q,x)==y for x,y in enumerate(vals))
 for x in [cap+1,P-2,P-1]:
  if x>cap:assert ev(q,x)==padded(a.atg(x),b.atg(x))
 return q,cap
# Existing archival support is used only as comparison, not as proof.
controls=json.loads(archive.read_text())
known=next(x for x in controls if x['p']==P)
factors=sorted(set(tuple(t['f'])for t in known['proof']if t['which']!='vertical'))
support=[1]
for f in factors:support=mul(support,list(f))
assert len(support)-1==222
print('old singular nonvertical factor degree',len(support)-1,'factor count',len(factors),flush=True)
G=[];out=[]
for i,j in [(2,3),(0,2),(1,2),(0,3),(1,3),(0,1)]:
 q,cap=resultant(polys[i],polys[j])
 if q is None:
  print('pair',i,j,'cap too high',cap,flush=True);continue
 if not q:
  print('pair',i,j,'identically zero resultant; cap',cap,flush=True);continue
 # Only g=0 guard is removed in the diagonal support.
 k=next(i for i,x in enumerate(q)if x);q1=q[k:]
 G=gcd(G,q1)
 rad=radical(G)
 inter=gcd(rad,support);extra,_=div(rad,inter)
 print('pair',i,j,'cap',cap,'degree',len(q)-1,'g-order',k,'gcd deg',len(G)-1,
       'rad degree',len(rad)-1,'known overlap',len(inter)-1,'extra',len(extra)-1,
       'elapsed',round(time.monotonic()-start,3),flush=True)
 out.append(dict(pair=[i,j],cap=cap,resultant=q,gOrder=k,gcd=G,rad=rad))
 if len(rad)==len(support) and inter==support:break
# If pairwise ambiguity remains, one predetermined linear combination
# (same sound necessity) in each direction, cap still < p.
if out and radical(G)!=support:
 for i in (2,3):
  a=polys[0]+2*polys[1]+4*polys[2]+8*polys[3]
  q,cap=resultant(polys[i],a)
  if not q:continue
  k=next(i for i,x in enumerate(q)if x);G=gcd(G,q[k:]);rad=radical(G);inter=gcd(rad,support)
  print('combo',i,'cap',cap,'degree',len(q)-1,'gcd deg',len(G)-1,
        'rad degree',len(rad)-1,'known overlap',len(inter)-1,
        'elapsed',round(time.monotonic()-start,3),flush=True)
  out.append(dict(pair=[i,'1,2,4,8'],cap=cap,resultant=q,gOrder=k,gcd=G,rad=rad))
  if rad==support:break
assert out
rad=radical(G);inter=gcd(rad,support);extra,rem=div(rad,inter);assert not rem
assert inter==support,'old nonvertical singular support absent from necessary R-family'
rec=dict(prime=P,orientation=U,raw=[r.serial()for r in raw],deflated=[dict(p=a.serial(),powers=xs)for a,xs in res],
         projections=out,gcd=G,radical=rad,archivedSupport=support,extra=extra)
b=json.dumps(rec,sort_keys=True,separators=(',',':')).encode()
print('FINAL R-family support degrees',len(rad)-1,'known',len(inter)-1,'extra',len(extra)-1,
      'receipt',hashlib.sha256(b).hexdigest(),'bytes',len(b),
      'elapsed',round(time.monotonic()-start,3),'RSS_KB',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,flush=True)
if '--emit' in sys.argv:print(b.decode())
