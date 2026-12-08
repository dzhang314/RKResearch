
from pathlib import Path
from ast import literal_eval
from math import comb
from fractions import Fraction as F
import re
from collections import defaultdict
import sys,hashlib,json,time
R=Path(sys.argv[1]); start=time.monotonic();P=1031;U=559
PINS=["e450c36a068fb4bef968f4335fa045025f123cb6733e93dc1dcaf9b2344dfc6a","3d2d34022ebc45d4d842039f1d6b26e2e572d47914127fdedcd25de059ed6f7a","d1da8ad9b5dd2d190d3096b262b4e9cfec01f65b7111ea652d09229300eb3f9b","9a0d953572b881c2e0ef69f131178bba8d37c8bc4ee462a582c2736d877e2e04","fff1fd8ff966fbea821e180704033c2b8ab200120e549435dd896b0c0bf3315a","8114d3ec2ba15a318b6708b87fc7bfda882e2c4d373d72a5406079a87ac7fa90","797ba4171acded642d1ba1d2243f6a61e4a7c113edde0929b70057bfd22e90aa","7accf3df20fbe0838d322425fb9b81f9c93496e2a0e374c6f929e95dca1b4ff9","a027e6720d1b5e2e9fc13d30c3ac7df0edc574d23ed1b1d8a725ea43238133fd","5d6a9b68b4d05dfa5372b8128a205f7993b7ea5b77463cd12e2be70ec5854a6e","b5342c30040822715fea24a6edbed28b12ecffb26739192f9ecbb0639ca15fc0","7b4735bce4387d2b41f63761e0d5c761633426f6fcaeee4c2e38c7bf673bb20f","416a90e3e8ac4f80f379b7296740282ccc67b225af7f715bff5edfd52090b4c8","0d33139973989e168e66cd6dac4fe9ce0e8b6be3e917dda1ec0553625ed66dc3","7897ef30fdb63cf2d2d6b8acc70ed611ef81da211b3b71015fcec9f722bd92bf","05050ba16a8128b6ef2aba1fa8e92f2e552a7f2bd02ac01dae795405c85bcc93","700a1fb652fd113e878c737648aa114307b74a6f4f577bff38ecae8af67f30a3","3d421460eeb45f4586a8dc2693aaf1a169b19a80b0c37d3c5a58ca22432da343","0ff4106abef02ca7895b17e6b67d7088953d00c3c515e8ae71f637255b3bcea8"]
for j,p in enumerate(PINS):assert hashlib.sha256((R/f'SDIRK8ValuationClockP{j:02}.lean').read_bytes()).hexdigest()==p
rows=[literal_eval(re.search(rf'def q{j}\s*:\s*List ZP\s*:=\s*(\[.*?\])\s*\n\s*end\s',(R/f'SDIRK8ValuationClockP{j:02}.lean').read_text(),re.S)[1])for j in range(19)]
z=(0,0);one=(1,0)
def add(a,b):return(a[0]+b[0],a[1]+b[1])
def mul(a,b):
 x,y=a;z,w=b;return x*z+y*w,x*w+y*z+2*y*w
def sc(a,c):return(a[0]*c,a[1]*c)
def pw(a,n):
 r=one
 for _ in range(n):r=mul(r,a)
 return r
# coefficients in V, g, (1,U)
S=defaultdict(lambda:z)
for j,xs in enumerate(rows):
 for k,aa in enumerate(xs):
  for v in range(k+1):
   f=sc(pw((0,1),j+k-v),comb(k,v))
   for i,a in enumerate(aa):S[i,j+v]=add(S[i,j+v],sc(f,a))
S={ij:x for ij,x in S.items()if x!=z}


# Exact tower products in the basis {1,U,s,W,U*s,...} with each new
# generator satisfying X²=r0+r1*X.  Relations are integral.
from itertools import permutations,combinations
from math import factorial,gcd,lcm
import time
def install(relations,base_res=(559,),square_layer=False,last_norm=False):
 global DIM,TAB,REL,BASE_RES,NORM,ZERO,ONE,UU,SQ,WW
 table=[[{0:1}]];m=1
 for r0,r1 in relations:
  assert len(r0)==len(r1)==m
  def scale_mul(p,r):
   out={}
   for i,x in p.items():
    for j,y in enumerate(r):
     if y:
      for k,z in table[i][j].items():out[k]=out.get(k,0)+x*y*z
   return {k:x for k,x in out.items()if x}
  new=[]
  for i in range(2*m):
   row=[]
   for j in range(2*m):
    p=table[i%m][j%m]
    if i>=m and j>=m:
     b=scale_mul(p,r0);b.update({k+m:v for k,v in scale_mul(p,r1).items()})
    elif i>=m or j>=m:b={k+m:v for k,v in p.items()}
    else:b=p
    row.append(b)
   new.append(row)
  table=new;m*=2
 DIM=m;TAB=[[tuple(p.items()) for p in row]for row in table];REL=relations
 NORM=last_norm
 if square_layer:
  BASE_RES=tuple((1,559,s,559*s%P)for s in (2*440-3,2*594-3))
 else:BASE_RES=((1,559),)
 assert len(BASE_RES[0])==(m//2 if last_norm else m)
 ZERO=Q0(0);ONE=Q0(1);UU=Q0(tuple(int(i==1)for i in range(m)))
 SQ=Q0(tuple(int(i==2)for i in range(m)))if square_layer else None
 WW=Q0(tuple(int(i==m//2)for i in range(m)))if last_norm else None
class Q0:
 __slots__=('a','d')
 def __init__(self,a=0,d=1):
  if isinstance(a,int):a=(a,)+(0,)*(DIM-1)
  assert d and len(a)==DIM
  c=gcd(d,*a)
  if d<0:c=-c
  self.a=tuple(x//c for x in a)if c!=1 else tuple(a);self.d=d//c
 @staticmethod
 def co(x):return x if isinstance(x,Q0)else Q0(x)
 def __bool__(x):return any(x.a)
 def __eq__(x,y):
  y=Q0.co(y);return x.d==y.d and x.a==y.a
 def __neg__(x):return Q0(tuple(-a for a in x.a),x.d)
 def __add__(x,y):
  y=Q0.co(y)
  if not x:return y
  if not y:return x
  g=gcd(x.d,y.d);a=x.d//g;b=y.d//g
  return Q0(tuple(i*b+j*a for i,j in zip(x.a,y.a)),a*y.d)
 __radd__=__add__
 def __sub__(x,y):return x+-Q0.co(y)
 def __rsub__(x,y):return Q0.co(y)+-x
 def __mul__(x,y):
  if isinstance(y,int):return Q0(tuple(a*y for a in x.a),x.d)
  if not isinstance(y,Q0):return NotImplemented
  if not x or not y:return ZERO
  if not any(y.a[1:]):return Q0(tuple(a*y.a[0] for a in x.a),x.d*y.d)
  if not any(x.a[1:]):return Q0(tuple(a*x.a[0] for a in y.a),x.d*y.d)
  out=[0]*DIM
  for i,a in enumerate(x.a):
   if a:
    for j,b in enumerate(y.a):
     if b:
      c=a*b
      for k,f in TAB[i][j]:out[k]+=c*f
  return Q0(tuple(out),x.d*y.d)
 __rmul__=__mul__
 def __pow__(x,n):
  y=ONE
  while n:
   if n&1:y=y*x
   n>>=1
   if n:x=x*x
  return y
 def inv(x):
  col=[x*Q0(tuple(int(i==j)for i in range(DIM)))for j in range(DIM)]
  a=[[F(col[j].a[i],col[j].d)for j in range(DIM)]+[F(int(i==0))] for i in range(DIM)]
  for i in range(DIM):
   k=next(j for j in range(i,DIM)if a[j][i]);a[i],a[k]=a[k],a[i];v=a[i][i];a[i]=[t/v for t in a[i]]
   for j in range(DIM):
    if j!=i and a[j][i]:
     v=a[j][i];a[j]=[s-v*t for s,t in zip(a[j],a[i])]
  v=[a[i][-1]for i in range(DIM)];d=lcm(*(x.denominator for x in v));r=Q0(tuple(int(t*d)for t in v),d)
  assert r*x==1 and r.d%P
  return r
 def red(x):
  d=pow(x.d,-1,P)
  m=len(BASE_RES[0])
  def ev(a,b):return sum(i*j for i,j in zip(a,b))%P
  if not NORM:return tuple(ev(x.a,b)*d%P for b in BASE_RES)
  r0,r1=REL[-1];out=[]
  for b in BASE_RES:
   a,c=ev(x.a[:m],b),ev(x.a[m:],b)
   out.append((a*a+a*c*ev(r1,b)-c*c*ev(r0,b))*d*d%P)
  return tuple(out)
 def bits(x):return max(x.d.bit_length(),*(abs(a).bit_length()for a in x.a))
 def serial(x):return [list(x.a),x.d]
Urel=((1,),(2,));srel=((3,0),(0,0))
def base(s=False):install([Urel,srel]if s else [Urel],square_layer=s)
def qpair(a,b):return Q0((a,b)+(0,)*(DIM-2))
def pmul(a,b,n):
 c=[ZERO]*min(n,len(a)+len(b)-1)
 for i,x in enumerate(a):
  if x:
   for j,y in enumerate(b[:n-i]):
    if y:c[i+j]+=x*y
 return c
def ppow(a,k,n=1000):
 z=[ONE]
 for _ in range(k):z=pmul(z,a,n)
 return z
def scale(a,k):return [x*k for x in a]
# S(t^d, seed(t)+t^r*Z) divided by t^offset, through exact
# cap relative powers (all lower coefficients checked to be zero).
def section(seed,r,d,offset,cap):
 lim=offset+cap
 pw=[[ONE]]
 for j in range(18):pw.append(pmul(pw[-1],seed,lim))
 A={}
 for(i,j),(a0,a1)in S.items():
  val=qpair(a0,a1)
  for k in range(j+1):
   m=d*i+r*k-offset
   if m>=cap:continue
   z=val*comb(j,k)
   for p,s in enumerate(pw[j-k][:cap-m]):
    if s:A[m+p,k]=A.get((m+p,k),ZERO)+z*s
 A={ij:a for ij,a in A.items()if a}
 assert min(i for i,j in A)==0,(r,d,offset,min(i for i,j in A))
 return A
def face(seed,r,d,offset,expect):
 A=section(seed,r,d,offset,1)
 got=[A.get((0,j),ZERO)for j in range(max(j for i,j in A)+1)]
 assert got==expect,(r,d,offset,[x.serial()for x in got],[x.serial()for x in expect])
 assert all(got[0].red()) and all(got[-1].red())
 return got
def centercheck():
 base();L=33461-13860*UU
 # zero diagonal fiber
 face([ZERO],0,1,0,scale(pmul(pmul(ppow([-ONE,ONE],6),ppow([-2*ONE,ONE],6),100),
    ppow([3*ONE,-6*ONE,2*ONE],3),100),104*L))
 face([ONE],1,2,6,scale(pmul(ppow([-8*ONE,ZERO,ONE],2),[-96*ONE,ZERO,13*ONE],100),-8*L))
 for eps in (1,-1):
  a=eps*2*(UU-1)
  face([ONE,a],2,2,8,scale(ppow([-12*ONE,ONE],2),-2048*L))
  face([ONE,a,12*ONE],3,2,10,scale([3042+242*UU,eps*(75-81*UU),ONE],-2048*L))
 face([2*ONE],2,1,12,scale(pmul(pmul(ppow([-504*ONE,ONE],2),ppow([224*ONE,ONE],2),100),
    [-80640*ONE,-240*ONE,ONE],100),-104*L))
 face([2*ONE,ZERO,504*ONE],3,1,14,scale([702100224-595413504*UU,52416-22176*UU,ONE],-2889082699776*L))
 face([2*ONE,ZERO,-224*ONE],3,1,14,scale([168792064+18264064*UU,25984+1344*UU,ONE],-1284036755456*L))
 # Distinct repeat roots, and disjoint simple factor roots.
 for a in (2*(UU-1),-2*(UU-1)):assert all((13*a*a-96).red())
 assert all((4*(UU-1)).red())
 for a in (504,-224):assert (a*a-240*a-80640)%P
 assert 728%P
 base(True);C=(3+SQ)*Q0(1,2);L=33461-13860*UU;G=15*C-9
 face([C],1,1,3,scale(pmul(ppow([-G,ONE],2),[-12*G,13*ONE],100),3*L*(2*C-3)))
 face([C,G],2,1,5,scale([59130*UU-93285*UU*C+45225*C-Q0(114669,4),
    198*UU-330*UU*C+300*C-189,ONE],27*L*(3*C-2)))
 assert all(G.red()) and (440-594)%P
 print('exact Newton face chain and disjoint repeated roots PASS',round(time.monotonic()-start,3),flush=True)
def rootjet(A,Z0,cap):
 B={};zp=[Z0**i for i in range(19)]
 for(i,j),a in A.items():
  for k in range(j+1):
   if i+k<cap:B[i,k]=B.get((i,k),ZERO)+a*zp[j-k]*comb(j,k)
 B={ij:b for ij,b in B.items()if b};assert (0,0)not in B
 assert all(B[0,1].red());D=B[0,1].inv()
 h=[ZERO]*cap;pp=[[ZERO]*cap for i in range(cap)];pp[0][0]=ONE
 for m in range(1,cap):
  for k in range(2,m+1):
   pp[k][m]=sum(h[j]*pp[k-1][m-j]for j in range(1,m-k+2))
  rr=sum(b*pp[k][m-i]for (i,k),b in B.items()if i+k<=m)
  h[m]=pp[1][m]=-rr*D
 zz=[Z0]+h[1:]
 # Independent polynomial composition of the branch equation.
 zp=[[ONE]]
 for j in range(18):zp.append(pmul(zp[-1],zz,cap))
 out=[ZERO]*cap
 for(i,j),a in A.items():
  if i<cap:
   for k,b in enumerate(zp[j][:cap-i]):out[i+k]+=a*b
 assert all(not x for x in out)
 assert all(x.d%P for x in zz)
 return zz,B[0,1]
class J:
 __slots__=('lo','a','end')
 def __init__(self,a=0,lo=0,end=None):
  if isinstance(a,(int,Q0)):a=[Q0.co(a)]
  while a and not a[-1]:a.pop()
  j=0
  while j<len(a) and not a[j]:j+=1
  self.a=a[j:];self.end=end
  self.lo=lo+j if self.a else (end if end is not None else 10000)
 @staticmethod
 def co(a):return a if isinstance(a,J)else J(a)
 def get(self,n):
  j=n-self.lo;return self.a[j]if 0<=j<len(self.a)else ZERO
 def __add__(a,b):
  b=J.co(b);lo=min(a.lo,b.lo);end=min(a.end if a.end is not None else 10000,b.end if b.end is not None else 10000)
  hi=min(end,max(a.lo+len(a.a)if a.a else lo,b.lo+len(b.a)if b.a else lo))
  return J([a.get(i)+b.get(i)for i in range(lo,hi)],lo,None if end>=10000 else end)
 __radd__=__add__
 def __neg__(a):return J([-x for x in a.a],a.lo,a.end)
 def __sub__(a,b):return a+-J.co(b)
 def __rsub__(a,b):return J.co(b)+-a
 def __mul__(a,b):
  if isinstance(b,int):return J([x*b for x in a.a],a.lo,a.end)
  b=J.co(b)
  if (not a.a and a.end is None)or(not b.a and b.end is None):return J(0)
  lo=a.lo+b.lo;end=min(a.end+b.lo if a.end is not None else 10000,b.end+a.lo if b.end is not None else 10000)
  top=lo+len(a.a)+len(b.a)-1 if a.a and b.a else lo;hi=min(end,top,lo+CAP)
  if hi<top and hi<end:end=hi
  z=[ZERO]*max(0,hi-lo)
  for i,x in enumerate(a.a[:hi-lo]):
   if x:
    for j,y in enumerate(b.a[:hi-lo-i]):
     if y:z[i+j]+=x*y
  return J(z,lo,None if end>=10000 else end)
 __rmul__=__mul__
 def __pow__(a,n):
  x=J(1)
  while n:
   if n&1:x=x*a
   a=a*a;n>>=1
  return x
 def shift(a,m):return J(a.a[:],a.lo-m,None if a.end is None else a.end-m)
 def info(a):return a.lo,a.end,(a.a[0].red()if a.a else None)
Q=J
pairs=list(combinations(range(4),2))
def wedge(a,b):return [a[i]*b[j]-a[j]*b[i]for i,j in pairs]
def vsub(a,b):return[x-y for x,y in zip(a,b)]
def vscl(a,k):return[x*k for x in a]
def vadd(a,b):return[x+y for x,y in zip(a,b)]
def head(g,v):return[2*g*g*v*v*(v-1),-2*g*v*(2*v-1)*(v-2),2*(v-1)**2*(v-2)]
def hop(g,h):return[(h[i-1]if i else 0)-g*(h[i]if i<len(h)else 0)for i in range(len(h)+1)]
def clock(h):return[0]+[(i+1)*x for i,x in enumerate(h)]
def mark(h,n,d):return[d*x-n*(h[j]if j<len(h)else 0)for j,x in enumerate(clock(h))]
def integ(a,b):return sum(x*y*(40320//factorial(i+j+1))for i,x in enumerate(a)for j,y in enumerate(b)if i+j<8)
def word(g,w):
 return [[40320//factorial(i+j+1)if w==0 else
          (40320//factorial(i+j+2)-g*(40320//factorial(i+j+1)))if w==2 else
          (i+1)*(40320//factorial(i+j+2)) for j in range(4)]for i in range(4)]
def ext(M,a,b):
 # det of induced 6x6 operator between wedge vectors
 return sum(a[k]*b[l]*(M[i][p]*M[j][q]-M[i][q]*M[j][p])for k,(i,j)in enumerate(pairs)for l,(p,q)in enumerate(pairs))
def det(m):
 r=Q(0)
 for p in permutations(range(len(m))):
  x=Q((-1)**sum(a>b for i,a in enumerate(p)for b in p[i+1:]))
  for i,j in enumerate(p):x*=m[i][j]
  r+=x
 return r
def rawqstar(g,u,v):
 M,C,T=[word(g,w)for w in [0,1,2]]
 def addmat(A,B):return[[a+b for a,b in zip(x,y)]for x,y in zip(A,B)]
 def Y(a,b):
  t=ext(T,a,b)
  return[t,ext(addmat(M,T),a,b)-ext(M,a,b)-t,ext(addmat(C,T),a,b)-ext(C,a,b)-t]
 def W(x):return wedge(hop(g,head(g,x)),head(g,x)+[0])
 def J(x):return vscl(wedge([-g**3,3*g*g,-3*g,Q(1)],[g*g*(x-1),g*(3-2*x),x-2,Q(0)]),4)
 Wu,Wv,Ju,Jv=W(u),W(v),J(u),J(v)
 cols=[Y(Ju,Jv),vscl(Y(Wu,Jv),-1),vscl(Y(Ju,Wv),-1),Y(Wu,Wv)]
 R0=[(-1)**i*det(list(zip(*(cols[:i]+cols[i+1:])))) for i in range(4)]
 du=u**3*(u-1)**2*(u-2);dv=v**3*(v-1)**2*(v-2)
 a=g*(3-u);d=g*(3-v)
 r0,r1,r2,r3=R0
 s1=g*du*r1;s2=g*dv*r2;s3=g*g*du*dv*r3
 q=[r0,s1+a*r0,s2+d*r0,s3+d*s1+a*s2+a*d*r0]
 fu=vsub(vscl(Ju,r0),vscl(Wu,r1));rv=vsub(vscl(Jv,r0),vscl(Wv,r2))
 # For middle4 contract T^t front and X^t front with rv.
 hf,hr=hop(g,head(g,u)),hop(g,head(g,v))
 def pushLeft(A):return[sum(hf[i]*A[i][j]for i in range(4))for j in range(4)]
 def pushRight(A):return[sum(A[i][j]*hr[j]for j in range(4))for i in range(4)]
 def middle(A,side):
  t=pushLeft(T)if side==0 else pushRight(T);x=pushLeft(A)if side==0 else pushRight(A);w=rv if side==0 else fu
  return sum(a*b for a,b in zip(wedge(t,x),w))
 return q,(middle(C,0),middle(M,0)),(middle(C,1),middle(M,1)),R0,(du,dv)

def normalize(p):
 m=min(a.lo for a in p);assert m<10000
 return tuple(a.shift(m)for a in p)
def rows(g,u,v,ls):
 r=head(g,v)
 B=1+2*v-v*v;k=4*v-B*(2-v);s=3*v-2;T=[2*s*(1+v)-2*k,-2*s*(2+v)+4*k,2*s-k];t0,t1,t2=T
 D=[-6*k-3*B*t1-2*t2*(B-1),6*k-2*t2*(B+1)];N=[-6*t0,6*(t0-t1),3*t1-6*t2,2*t2]
 Tf=[1+u,u-4,5-2*u];a0,a1,a2=Tf;eps=2+4*u;F=[-6*a0,6*(a0-a1),3*a1-6*a2,2*a2]
 def hom(A,n,d):return sum(x*n**i*d**(len(A)-i-1)for i,x in enumerate(A))
 M=[]
 for i,(n,d) in enumerate(ls[:3]):
  p=[J(1)]
  for j,(nn,dd) in enumerate(ls[:5]):
   if i!=j:p=mark(p,nn,dd)
  n6,d6=ls[5];e=integ(mark(p,n6,d6),r);o=(n*d6-d*n6)*integ(hop(g,p),r)
  y=d-n;dd=g*d
  be=6*B*k*o-hom(D,y,dd)*e;ze=6*hom(T,y,dd)*o-hom(N,y,dd)*e
  P6=hom(F,n,dd);row=[P6*be,eps*dd*ze,eps*y*ze]
  M.append(row)
 return M
def make_branch(tag):
 # All final roots represented by a monic integer quadratic (except
 # C-simple, already rational in U,s). Field reductions of the final
 # coefficient are certified by its quadratic norm, not root sampling.
 if tag=='one-simple':
  install([Urel,((1248,0),(0,0))],last_norm=True)
  return [ONE],1,2,6,WW*Q0(1,13),2
 if tag in ('one-plus','one-minus'):
  eps=1 if tag=='one-plus' else -1
  install([Urel,((-3042,-242),(-75*eps,81*eps))],last_norm=True)
  return [ONE,eps*2*(UU-1),12*ONE],3,2,10,WW,2
 if tag=='two-simple':
  install([Urel,((80640,0),(240,0))],last_norm=True)
  return [2*ONE],2,1,12,WW,2
 if tag=='two-504':
  install([Urel,((-702100224,595413504),(-52416,22176))],last_norm=True)
  return [2*ONE,ZERO,504*ONE],3,1,14,WW,2
 if tag=='two-minus224':
  install([Urel,((-168792064,-18264064),(-25984,-1344))],last_norm=True)
  return [2*ONE,ZERO,-224*ONE],3,1,14,WW,2
 if tag=='C-simple':
  base(True);C=(3+SQ)*Q0(1,2)
  return [C],1,1,3,(15*C-9)*Q0(12,13),2
 if tag=='C-repeat':
  base(True);C=(3+SQ)*Q0(1,2)
  r0=-4*(59130*UU-93285*UU*C+45225*C-Q0(114669,4))
  r1=-2*(198*UU-330*UU*C+300*C-189)
  assert r0.d==r1.d==1
  install([Urel,srel,(r0.a,r1.a)],square_layer=True,last_norm=True)
  C=(3+SQ)*Q0(1,2)
  return [C,15*C-9],2,1,5,WW*Q0(1,2),4
 raise ValueError(tag)
def replay(tag,cap):
 global CAP
 CAP=cap; seed,r,d,off,Z0,count=make_branch(tag)
 # Final chart leading constant and derivative both units.  The
 # discriminant/unit norm also certifies the chosen integral lifting.
 A=section(seed,r,d,off,CAP)
 assert all(A[0,0].red()) and all(Z0.red())
 zz,D=rootjet(A,Z0,CAP)
 v=J(seed+[ZERO]*max(0,r-len(seed))+zz,0,r+CAP)
 g=J(1,d);u=J(UU)
 q,m4,m5,norm,guards=rawqstar(g,u,v)
 ls=[(g*(1+u),J(1)),(g*(1+2*u),J(1)),(q[1],q[0]),m4,m5,(q[0]-q[2],q[0])]
 # Record exact powers removed from each pair and row; may be used
 # to transport the determinant congruence without dividing a unit
 # by any coefficient.
 pair_powers=[min(a.lo for a in p)for p in ls]
 if any(m>=10000 or all(not x.a for x in p) for p,m in zip(ls,pair_powers)):return None
 ls=[normalize(p)for p in ls]
 M=rows(g,u,v,ls);row_powers=[min(a.lo for a in p)for p in M]
 if any(m>=10000 or all(not x.a for x in p)for p,m in zip(M,row_powers)):return None
 reduced=[normalize(p)for p in M];z=det(reduced)
 if not z.a or (z.end is not None and z.lo>=z.end):return None
 if not all(z.a[0].red()):
  print(tag,'UNPAID nonunit first exact determinant head',z.info(),flush=True)
  return dict(tag=tag,count=count,cap=cap,unpaid='nonunit determinant head',leading=z.info())
 # Integral exact arithmetic: initial denominators only 2/13;
 # derivative inverse was checked p-integral; all ring arithmetic
 # remains p-integral. Explicitly verify stored output denominators.
 assert all(a.d%P for p in ls for x in p for a in x.a)
 assert all(a.d%P for p in reduced for x in p for a in x.a)
 # Adequate guarded denominators in the actual cofactor fit.
 assert all(x.a and x.lo<(x.end or 10000)for x in [q[0],m4[1],m5[1]])
 def show(x):return [x.lo,x.end,x.a[0].serial() if x.a else None,x.info()[2]]
 rec=dict(tag=tag,count=count,cap=CAP,relations=REL,seed=[a.serial()for a in seed],gpower=d,
  ratioPower=r,commonOrder=off,root=[Z0.serial(),D.serial()],jet=[a.serial()for a in zz],
  q=[show(x)for x in q],normalCofactors=[show(x)for x in norm],middle=[[show(a)for a in p]for p in (m4,m5)],
  pairPowers=pair_powers,pairs=[[show(x)for x in p]for p in ls],
  rowPowers=row_powers,rows=[[show(x)for x in p]for p in reduced],leading=show(z))
 b=json.dumps(rec,sort_keys=True,separators=(',',':')).encode()
 print(tag,'PASS','roots',count,'cap',cap,'rootNorm',Z0.red(),'DNorm',D.red(),
   'cofOrders',[x.lo for x in q],'pairs',pair_powers,'rows',row_powers,'det',z.info(),
   'raw total order',sum(row_powers)+z.lo,'bits',max(a.bits()for a in zz),
   'receipt',hashlib.sha256(b).hexdigest(),'bytes',len(b),'elapsed',round(time.monotonic()-start,3),flush=True)
 return rec
centercheck()
tags=('one-simple','one-plus','one-minus','two-simple','two-504','two-minus224','C-simple','C-repeat')
results=[]
for tag in tags:
 # Initial CAP chosen conservatively based on preliminary simple-branch
 # measurement. A single precision-only extension is allowed per branch.
 rec=replay(tag,11)
 if rec is None:
  if time.monotonic()-start>21:raise TimeoutError('insufficient time to extend precision '+tag)
  print(tag,'precision insufficient at 11; extending to 19',flush=True)
  rec=replay(tag,19)
 if rec is None:rec=dict(tag=tag,count=make_branch(tag)[-1],unpaid='insufficient precision at 19')
 results.append(rec)
assert sum(x['count']for x in results)==18
b=json.dumps(dict(version=1,prime=P,orientation=559,leaves=results),sort_keys=True,separators=(',',':')).encode()
print('PAID',sum(x['count']for x in results if 'unpaid'not in x),'OF 18 FINAL LEAVES EXACT',hashlib.sha256(b).hexdigest(),'bytes',len(b),'elapsed',round(time.monotonic()-start,3),flush=True)
if '--emit' in sys.argv:print(b.decode())
