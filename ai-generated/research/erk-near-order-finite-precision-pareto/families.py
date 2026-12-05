"""Exact rational near-order p5/p6 families, independently replayed table data."""
from pathlib import Path
from functools import cache
from collections import Counter
import gmpy2 as G
import math,json,hashlib,gzip
Q=G.mpq; BASE=Path(__file__).resolve().parent
W=BASE.parents[1]; REPO=W/'rk-main/ai-generated/research'
FAMILIES={'p5-exact4':(5,4,2,5),'p5-exact4-sharp':(5,4,2,5),'p5-relaxed':(5,2,2,3),'p6-exact5':(6,5,1,6),'p5-H':(5,4,2,5)}
def small5(t,kind,R=Q):
 u=t;v=R(2,5);m0=R(1);m1=R(1,2);m2=R(1,3);md=R(1,6);m3=R(1,4);mCd=R(1,8);mu=R(1,24);mA2=R(1,12)
 if kind=='p5-exact4':
  k=1+t/36;w=1+t*t/144;a=2-5*t+t*t/36;s2=R(1,40)-t*t/5760;chi=R(1,120)-t*t/17280
 elif kind=='p5-exact4-sharp':
  v=R(4234102651,10**10);B0=(3-5*v)/(60*(1-v));A0=(5*v*v-5*v+2)/(2*v*(3-5*v));K=B0/A0
  k=1+K*t;w=1-K*t*t/4;a=2-5*t+K*t*t;s2=R(1,40)-K*t*t/160;chi=R(1,120)-K*t*t/480
 else:
  assert kind=='p5-relaxed';K=R(1,36);k=1+K*t;w=R(1);a=2-5*t+K*R(5,8)*t*t;s2=R(1,40)-K*t*t/256;chi=R(1,120)-K*t*t/768
  m2+=119*K*t*t/4608;md+=5*K*t*t/192;mCd+=49*K*t*t/9216;mu+=K*t*t/256
  p0=m2-u*m1-a*md;q0=m3-u*m2-a*mCd;mA2=p0-q0+u*md+a*mu
 U=24*(mA2-u*md-a*mu);D=v*(v-u)/a
 B=(a*(s2-v*mu)+(k-v)*U/24)/(k*(k-u)*(k-v));E=(s2-v*mu)/(B*(k-v));z=chi/(B*D)
 p0=m2-u*m1-a*md;q0=m3-u*m2-a*mCd;rho=24*(q0-w*p0)/U;T=m3-(u+v)*m2+u*v*m1
 b4=B*rho/(k-w);b3=(mCd-w*md-rho*B*E)/((v-w)*D)
 b5=(T-b4*k*(k-u)*(k-v))/(w*(w-u)*(w-v));b2=(m1-b3*v-b4*k-b5*w)/u;b1=m0-b2-b3-b4-b5
 V=(md-b3*D-b4*E)/b5;l3=(k*mu-s2)/((k-v)*D)
 x=D/u;y=(E-z*v)/u;s=B/b5;a53=(l3-b4*z)/b5;a52=(V-a53*v-s*k)/u
 return ((),(u,),(v-x,x),(k-y-z,y,z),(w-a52-a53-s,a52,a53,s)),(b1,b2,b3,b4,b5)
def near6(t,R=Q):
 u,v,w,x=t,R(1,4),R(2,3),1+t;c=[R(0),u,v,w,x,R(1)];nodes=(R(0),v,w,x,R(1));ws=[]
 for i,ci in enumerate(nodes):
  a=[R(1)]
  for j,cj in enumerate(nodes):
   if j==i:continue
   b=[R(0)]*(len(a)+1)
   for k,z in enumerate(a):b[k]-=z*cj;b[k+1]+=z
   a=b
  ws.append(sum(a[k]/(k+1)for k in range(len(a)))/math.prod(ci-cj for j,cj in enumerate(nodes)if j!=i))
 b=(ws[0],R(0),*ws[1:]);X=(5*w-2)/(120*v*(w-v));Y=(2-5*v)/(120*w*(w-v));p=b[4]*(1-x)
 A=[[R(0)]*i for i in range(6)];A[1][0]=u;A[3][2]=w*(w-v)/(3*v*v*(2-5*v))
 A[4][3]=Y/p;A[4][2]=(X-b[3]*(1-w)*A[3][2])/p;A[5][4]=p/b[5]
 A[5][3]=(b[3]*(1-w)-b[4]*A[4][3])/b[5];A[5][2]=(b[2]*(1-v)-b[3]*A[3][2]-b[4]*A[4][2])/b[5]
 for i in range(2,6):
  A[i][1]=(c[i]*c[i]/2-sum(A[i][j]*c[j]for j in range(2,i)))/u;A[i][0]=c[i]-sum(A[i][1:])
 return tuple(map(tuple,A)),b
def exactH(u,v,w,R=Q):
 Z=10*u*v-5*u-5*v+3;L=50*u*v-20*u-20*v+9;S=Z+(w-1)*L
 D=v*(v-u)/(2-5*u);B=Z/(60*(1-u)*(1-v));z=1/(120*B*D);E=(3-5*v)/(120*(1-v)*B);x=D/u;y=(E-z*v)/u
 b3=(5*u-2)*(10*v*w-10*v-2*w+3)/(60*v*(u-v)*(v-1)*(v-w))
 b4=(8*w-7)*B/(w-1);b5=-S/(60*w*(u-w)*(v-w)*(w-1));b2=(R(1,2)-b3*v-b4-b5*w)/u;b1=1-b2-b3-b4-b5
 l3=1/(60*(1-v)*D);l2=(R(1,6)-l3*v-B)/u;s=B/b5;tt=(l3-b4*z)/b5;rr=(l2-b3*x-b4*y)/b5
 return ((),(u,),(v-x,x),(1-y-z,y,z),(w-rr-tt-s,rr,tt,s)),(b1,b2,b3,b4,b5)
@cache
def h_poly():
 import sympy as S
 R=S.Rational;u,v,w,t=S.symbols('u v w t');A,b=exactH(u,v,w,R);D=v*(v-u)/(2-5*u)
 Z=10*u*v-5*u-5*v+3;L=50*u*v-20*u-20*v+9;P=Z+(w-1)*L;B=Z/(60*(1-u)*(1-v));E=(3-5*v)/(120*(1-v)*B)
 F0=w*(u-w)*(20*v*w-15*v-9*w+6)/(2*P);q=20*(b[2]*D*D+b[3]*E*E+b[4]*F0*F0)-1
 N=S.cancel(12*(5*u-2)*Z*P*q);assert S.Poly(N,u,v,w).as_expr()==N
 poly=S.Poly(S.fraction(S.cancel(N.subs({u:(t+5*v-3)/(10*v-5),w:1+t*t/4})))[0],v,t);d={}
 for (i,j),a in poly.terms():d.setdefault(i,[]).append((j,Q(int(a.p),int(a.q))))
 return d
def h_family(t):
 p=h_poly();co={i:sum(a*t**j for j,a in r)for i,r in p.items()}
 def f(v):
  r=Q(0)
  for i in range(max(co),-1,-1):r=r*v+co.get(i,0)
  return r
 lo,hi=Q(33,100),Q(38,100);a,b=f(lo),f(hi);assert a*b<0,(float(t),a,b)
 while hi-lo>t**6:
  m=(lo+hi)/2;q=f(m)
  if not q:lo=hi=m;break
  if a*q>0:lo,a=m,q
  else:hi,b=m,q
 v=(lo+hi)/2;u=(t+5*v-3)/(10*v-5);w=1+t*t/4
 return exactH(u,v,w),[str(lo),str(hi)]
def make(kind,t):
 if kind=='p6-exact5':return near6(t)
 if kind=='p5-H':return h_family(t)[0]
 return small5(t,kind)
@cache
def size(t):return 1+sum(map(size,t))
@cache
def fac(t):return size(t)*math.prod(map(fac,t))
@cache
def sym(t):return math.prod(map(sym,t))*math.prod(math.factorial(n)for n in Counter(t).values())
@cache
def trees(n):
 if n==1:return ((),)
 a=[t for k in range(1,n)for t in trees(k)]
 def part(r,start):
  if not r:yield ();return
  for j in range(start,len(a)):
   t=a[j];d=size(t)
   if d<=r:
    for z in part(r-d,j):yield (t,)+z
 return tuple(part(n-1,0))
def weights(T,p):
 A,b=T;s=len(b)
 @cache
 def phi(t):return (Q(1),)*s if not t else tuple(math.prod(x)for x in zip(*(ap(q)for q in t)))
 @cache
 def ap(t):
  v=phi(t);return tuple(sum(a*v[j]for j,a in enumerate(row))for row in A)
 return [[sum(a*v for a,v in zip(b,phi(t)))for t in trees(n)]for n in range(1,p+1)]
def rel(T,p):return [[fac(t)*v-1 for t,v in zip(trees(n),r)]for n,r in enumerate(weights(T,p),1)]
def roundT(T,q):
 A,b=T
 with G.context(precision=q,round=G.RoundToNearest):
  rn=lambda x:Q(G.mpfr(x))
  return tuple(tuple(map(rn,r))for r in A),tuple(map(rn,b))
def grouped_repr(T,rn=lambda x:x):
 A,b=T
 return tuple((rn(r[0]+r[1]),rn(r[1]),*map(rn,r[2:]))if len(r)>=2 else tuple(map(rn,r))for r in A),(*map(rn,b[:-2]),rn(b[-2]+b[-1]),rn(b[-1]))
def grouped(T,q):
 with G.context(precision=q):
  A,b=grouped_repr(T,lambda x:Q(G.mpfr(x)))
 return tuple((r[0]-r[1],*r[1:])if len(r)>=2 else r for r in A),(*b[:-2],b[-2]-b[-1],b[-1])
def polynomials(T):
 A,b=T;s=len(b);P=[(Q(1),)]
 for i,row in enumerate(A[1:],1):P.append((Q(1),)+tuple(sum(a*(P[j][k]if k<len(P[j])else 0)for j,a in enumerate(row))for k in range(i)))
 V=[None]*s;V[-1]=(b[-1],)
 for i in range(s-2,-1,-1):V[i]=(b[i],)+tuple(sum(A[j][i]*(V[j][k]if k<len(V[j])else 0)for j in range(i+1,s))for k in range(s-i-1))
 R=(Q(1),)+tuple(sum(b[i]*(P[i][k]if k<len(P[i])else 0)for i in range(s))for k in range(s))
 return P,V,R
def poly(a,z):
 r=0
 for x in reversed(a):r=r*z+x
 return r
def power(a):
 n,d=abs(int(Q(a).numerator)),int(Q(a).denominator)
 return n>0 and n&(n-1)==0 and d&(d-1)==0
def scalar_energy(T,z,P=None):
 A,b=T;F,V,R=P or polynomials(T);f=[poly(p,z)for p in F];w=[poly(v,z)for v in V];e=Q(0)
 for i,row in enumerate(A):
  if not any(row):continue
  s=Q(0)
  for j,a in enumerate(row):
   if not a:continue
   r=a*f[j]
   if not power(a):e+=(w[i]*z*r)**2
   if s:e+=(w[i]*z*(s+r))**2
   s+=r
  e+=(w[i]*f[i])**2
 s=Q(0)
 for i,a in enumerate(b):
  if not a:continue
  r=a*f[i]
  if not power(a):e+=r*r
  if s:e+=(s+r)**2
  s+=r
 if not s:return None
 return math.sqrt(float(e/(6*s*s)))
def store(T):return {'A':[list(map(str,r))for r in T[0]],'b':list(map(str,T[1]))}
def load(z):return tuple(tuple(Q(a)for a in r)for r in z['A']),tuple(map(Q,z['b']))
def gzwrite(p,z):
 with gzip.GzipFile(p,'wb',mtime=0)as f:f.write(json.dumps(z,sort_keys=True,separators=(',',':'),allow_nan=False).encode())
def gzread(p):
 with gzip.open(p,'rt')as f:return json.load(f)
def dump(p,z):Path(p).write_text(json.dumps(z,sort_keys=True,indent=1,allow_nan=False)+'\n')
