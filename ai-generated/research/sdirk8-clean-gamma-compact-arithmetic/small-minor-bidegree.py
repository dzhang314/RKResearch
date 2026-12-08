#!/usr/bin/env python3
"""Bidegree/content pilot for the two smallest clean-source minors.

All calculations in F_1031[g,V], U=559. The common g and vertical
factors are removed only because this is the unit, nonvertical chart.
Other diagonal contents are recorded, not discarded as guards.
"""
import sys,time,hashlib,json,struct,resource,runpy
from pathlib import Path
from itertools import combinations,permutations
from math import factorial
P=1031;U=559;start=time.monotonic()
if 'support_data' not in globals():
 sp=Path(__file__).with_name('singular-r-support.py')
 assert hashlib.sha256(sp.read_bytes()).hexdigest()=='4412a4dc0f196f77a3d331512217769768a832b64cbeb50d2842678e1349b11c'
 support_data=runpy.run_path(str(sp))
class B:
 __slots__=('d','m','n')
 def __init__(self,d=0):
  if isinstance(d,int):d={(0,0):d}
  self.d={i:a%P for i,a in d.items()if a%P}
  self.m=max((i for i,j in self.d),default=-1);self.n=max((j for i,j in self.d),default=-1)
 @staticmethod
 def co(a):return a if isinstance(a,B)else B(a)
 def __bool__(a):return bool(a.d)
 def degree(a):return a.m,a.n
 def __eq__(a,b):return a.d==B.co(b).d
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
  b=B.co(b)
  if not a or not b:return B(0)
  if len(a.d)*len(b.d)<20000:
   d={}
   for (i,j),x in a.d.items():
    for (k,l),y in b.d.items():d[i+k,j+l]=d.get((i+k,j+l),0)+x*y
   return B(d)
  # Kronecker stride prevents V carry; integer radix prevents
  # coefficient carry. All inputs have canonical nonnegative residues.
  stride=a.n+b.n+1;m=a.m+b.m
  bound=min(len(a.d),len(b.d))*(P-1)**2
  width,typ=(4,'I')if bound<2**32 else (8,'Q')
  assert bound<2**(8*width)
  def pack(z):
   xs=[0]*(z.m*stride+z.n+1)
   for(i,j),x in z.d.items():xs[i*stride+j]=x
   return int.from_bytes(struct.pack('<%d%s'%(len(xs),typ),*xs),'little')
  n=(m+1)*stride
  out=struct.unpack('<%d%s'%(n,typ),(pack(a)*pack(b)).to_bytes(width*n,'little'))
  return B({divmod(i,stride):x%P for i,x in enumerate(out)if x%P})
 __rmul__=__mul__
 def __pow__(a,n):
  z=B(1)
  while n:
   if n&1:z=z*a
   n>>=1
   if n:a=a*a
  return z
 def divV(a,c):
  q={};r={}
  for i in set(i for i,j in a.d):
   x=0
   for j in range(a.n,0,-1):
    x=(a.d.get((i,j),0)+c*x)%P
    if x:q[i,j-1]=x
   x=(a.d.get((i,0),0)+c*x)%P
   if x:r[i,0]=x
  return B(q),B(r)
 def divGpower(a,n):
  assert all(i>=n for i,j in a.d)
  return B({(i-n,j):x for(i,j),x in a.d.items()})
 def serial(a):return [[i,j,x]for(i,j),x in sorted(a.d.items())]
g=B({(1,0):1});v=B({(0,1):1});u=B(U)
def strip(ps):
 # Strip only chart-unit factors; exact reconstruction checked.
 orig=ps[:];k=min(i for a in ps for i,j in a.d);ps=[a.divGpower(k)for a in ps];orders=[k]
 for c in (0,1,2):
  s=0
  while any(a.n>0 for a in ps):
   qs=[a.divV(c)for a in ps]
   if any(r for q,r in qs):break
   ps=[q for q,r in qs];s+=1
  orders.append(s)
 fac=g**orders[0]*v**orders[1]*(v-1)**orders[2]*(v-2)**orders[3]
 assert all(a==fac*b for a,b in zip(orig,ps))
 return ps,orders
def plist(a,j):
 return [a.d.get((i,j),0)for i in range(a.m+1)]
def content(a):
 gd=support_data['gcd'];trim=support_data['trim'];z=[]
 for j in range(a.n+1):
  z=gd(z,trim(plist(a,j)))
  if z==[1]:break
 return z
def stats(xs):return [(a.degree(),len(a.d))for a in xs]
def show(name,xs):
 print(name,stats(xs),'elapsed',round(time.monotonic()-start,3),'RSS_KB',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,flush=True)
pairs=list(combinations(range(4),2))
def wedge(a,b):return[a[i]*b[j]-a[j]*b[i]for i,j in pairs]
def vscale(a,x):return [x*z for z in a]
def vsub(a,b):return[x-y for x,y in zip(a,b)]
def head(g,v):return[2*g*g*v*v*(v-1),-2*g*v*(2*v-1)*(v-2),2*(v-1)**2*(v-2)]
def hop(g,h):return[(h[i-1]if i else 0)-g*(h[i]if i<len(h)else 0)for i in range(len(h)+1)]
def clock(h):return[0]+[(i+1)*x for i,x in enumerate(h)]
def W(g,x):return wedge(hop(g,head(g,x)),head(g,x)+[B(0)])
def J(g,x):return vscale(wedge([-g**3,3*g*g,-3*g,B(1)],[g*g*(x-1),g*(3-2*x),x-2,B(0)]),4)
def mass(j):return 40320//factorial(j+1)if j<8 else 0
def word(w):
 return [[mass(i+j)if w==0 else (i+1)*mass(i+j+1)if w==1 else mass(i+j+1)-g*mass(i+j)for j in range(4)]for i in range(4)]
# R/g² exact modular deflation, already proved by support pilot.
R0=[B(a.d).divGpower(2)for a in support_data['raw']]
r0,r1,r2,r3=R0
du=u**3*(u-1)**2*(u-2);dv=v**3*(v-1)**2*(v-2);a=g*(3-u);d=g*(3-v)
s1=g*du*r1;s2=g*dv*r2;s3=g*g*du*dv*r3
q=[r0,s1+a*r0,s2+d*r0,s3+d*s1+a*s2+a*d*r0]
show('unit primitive q',q)
M,C,T=[word(w)for w in (0,1,2)]
hf,hr=hop(g,head(g,u)),hop(g,head(g,v))
fu=vsub(vscale(J(g,u),r0),vscale(W(g,u),r1))
rv=vsub(vscale(J(g,v),r0),vscale(W(g,v),r2))
def pushLeft(A,h=hf):return[sum(h[i]*A[i][j]for i in range(4))for j in range(4)]
def pushRight(A):return[sum(A[i][j]*hr[j]for j in range(4))for i in range(4)]
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def middle(A,side):
 t=pushLeft(T)if side==0 else pushRight(T);x=pushLeft(A)if side==0 else pushRight(A);w=rv if side==0 else fu
 return dot(wedge(t,x),w)
m4=[middle(C,0),middle(M,0)];m5=[middle(C,1),middle(M,1)]
f2=vsub(vscale(clock(head(g,u)),q[0]),vscale(head(g,u)+[B(0)],q[1]))
rho=[dot(pushLeft(T,f2),hr),q[0]*dot(pushLeft(T),hr)]
show('deflated middle4',m4);show('deflated middle5',m5);show('fifth coupling rho',rho)
rawpairs=[[g*(1+u),B(1)],[g*(1+2*u),B(1)],[q[1],q[0]],m4,m5,[q[0]-q[2],q[0]]]
pp=[strip(x)for x in rawpairs];ls=[z for z,k in pp]
rho,rhoOrders=strip(rho)
print('pair orders',[k for z,k in pp],'rho orders',rhoOrders,flush=True)
show('normalized deck',sum(ls,[]))
# Homogeneous nodal read using commuting (d*z-n) factors, with k!
# converting ordinary polynomial powers to the mark-flow recurrence.
def attach(p,n,d):
 return [(d*p[j-1]if j else 0)-(n*p[j]if j<len(p)else 0)for j in range(len(p)+1)]
def integrate(p,h):
 return sum(x*y*(factorial(i)*mass(i+j))for i,x in enumerate(p)for j,y in enumerate(h)if i+j<8)
b=1+2*v-v*v;k=4*v-b*(2-v);s=3*v-2
t0,t1,t2=2*s*(1+v)-2*k,-2*s*(2+v)+4*k,2*s-k
D=[-6*k-3*b*t1-2*t2*(b-1),6*k-2*t2*(b+1)]
N=[-6*t0,6*(t0-t1),3*t1-6*t2,2*t2]
F=[-6*(1+u),B(30),15*u-42,10-4*u];ft=[1+u,u-4,5-2*u]
def hom(A,n,d):return sum(x*n**i*d**(len(A)-i-1)for i,x in enumerate(A))
h=head(g,v);hhop=hop(g,h)
rows=[];rowOrders=[]
for i,(n,d)in enumerate(ls[:4]):
 p=[B(1)]
 for j,(n0,d0)in enumerate(ls[:5]):
  if i!=j:p=attach(p,n0,d0)
 n6,d6=ls[5];e=integrate(attach(p,n6,d6),h)
 # Hop is dual shift minus g; hop(g,h) multiplies the rear head by
 # (z-g), giving precisely the same integrated moment.
 o=(n*d6-d*n6)*integrate(p,hhop)
 dd=g*d;y=d-n;be=6*b*k*o-hom(D,y,dd)*e;ze=6*hom([t0,t1,t2],y,dd)*o-hom(N,y,dd)*e
 ph=hom(F,n,dd);sc=B(1)
 if i==3:
  an,ad=ls[2];ad=g*ad;rn,rd=rho;sc=rn*ad
  ph=sc*ph-6*rd*(n*ad-an*dd)*hom(ft,n,dd)
 row=[ph*be,(2+4*u)*sc*dd*ze,(2+4*u)*sc*y*ze]
 rr,ro=strip(row);rows.append(rr);rowOrders.append(ro)
 show('row '+str(i)+' stripped '+str(ro),rr)
def det3(A):
 a,b,c=A
 return a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0])
out=[]
for i in (3,2):
 a=det3(rows[:i]+rows[i+1:]);(p,),orders=strip([a]);c=content(p)
 show('minor '+str(i)+' stripped '+str(orders),[p])
 print('minor',i,'diagonal content degree',len(c)-1,'coeffs',c if len(c)<=30 else 'retained in receipt',flush=True)
 out.append(dict(omitted=i,orders=orders,degree=p.degree(),content=c,polynomial=p.serial()))
 rec=dict(p=P,u=U,pairs=[k for z,k in pp],rhoOrders=rhoOrders,rowOrders=rowOrders,minors=out)
 b0=json.dumps(rec,sort_keys=True,separators=(',',':')).encode()
 print('checkpoint',i,hashlib.sha256(b0).hexdigest(),'bytes',len(b0),flush=True)
print('TWO SMALLEST MINORS EXACT BIDEGREES AND CONTENT',hashlib.sha256(b0).hexdigest(),'bytes',len(b0),
 'elapsed',round(time.monotonic()-start,3),'RSS_KB',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,flush=True)
if '--emit' in sys.argv:print(b0.decode())
