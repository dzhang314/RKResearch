from pathlib import Path
from importlib.machinery import SourceFileLoader
from math import comb
from collections import defaultdict
import sys,json,hashlib
D=Path(__file__).resolve().parent;R=D.parent;sys.path.insert(0,str(R/'sdirk-eight-depth-nine-clock-rank-three'));import sources as so
SS,q,ZZ,Z,F=so.S,so.q,so.ZZ,so.Z,so.F;C=ZZ.get(('g','u','v'));g,u,v=C.gens()
from functools import reduce
def add(x,y):return[(x[i]if i<len(x)else 0)+(y[i]if i<len(y)else 0)for i in range(max(len(x),len(y)))]
def sub(x,y):return add(x,[-s for s in y])
def sc(x,t):return [h*t for h in x]
def mul(x,y):return [sum((x[i]*y[k-i]for i in range(max(0,k-len(y)+1),min(k+1,len(x)))),C.constant(0))for k in range(len(x)+len(y)-1)]
def div(x,y):
 a=x[:];z=[0]*(len(x)-len(y)+1)
 while len(a)>=len(y):
  j=len(a)-len(y);m=a[-1];z[j]=m
  for i,t in enumerate(y):a[i+j]-=m*t
  assert a.pop().is_zero()
 assert all(x.is_zero()for x in a);return z
def local(g,u):
 beta=1+2*u-u*u;k=4*u-beta*(2-u);j=4*u**3-12*u*u+3*u+2;m=k*beta*j;h=2*u*u*m;sites=[1+i*u for i in range(3)];z=[m,k*beta*beta*j,-beta*beta*j*j];iz=[m,k*j,-k*k];Ls=[sum(t*(g*x)**i for i,t in enumerate((1,-20,90,-140,70)))for x in sites]
 def interp(w):return[sum((1,-2,1)[i]*[sites[(i+1)%3]*sites[(i+2)%3],-sites[(i+1)%3]-sites[(i+2)%3],1][n]*w[i]for i in range(3))for n in range(3)]
 D=interp(z);P=interp([x*y for x,y in zip(iz,Ls)]);U=sc(sub([C.constant(0)]+[x*(6//(i+1))for i,x in enumerate(D)],sc(D,6)),beta);V=[-6*h-3*beta*D[1]-2*D[2]*(beta-1),6*h-2*D[2]*(beta+1)];phi=mul(mul([-sites[0],C.constant(1)],[-sites[1],C.constant(1)]),[-sites[2],C.constant(1)])
 e0=div(sub(sc(mul([t*g**i for i,t in enumerate((1,-20,90,-140,70))],mul(V,V)),h),mul(P,mul(U,V))),phi);e1=div(sub(mul(D,mul(U,V)),sc(mul(U,U),h)),phi);gs=reduce(lambda a,b:a.gcd(b),e0+e1);assert gs==-32*u**6*beta**3*j**2;print('original local coefficient gcd = -32 u^6 beta^3 j^2',flush=True);return [x//gs for x in e0],[x//gs for x in e1]
def form(js,co,A,B):
 j0=g*js[0];j1=js[1];w=j0.gcd(j1);j0,j1=[x//w for x in(j0,j1)];q0,q1=co[1],co[2];w=q0.gcd(q1);q0,q1=[x//w for x in(q0,q1)]
 print('rank-regular rational fourth and B', [x.degrees()for x in(j0,j1,q0,q1)],'local',[x.degrees()for x in A+B],flush=True)
 F=sum((a*q0+b*q1)*j1**i*j0**(3-i) for i,(a,b)in enumerate(zip(A,B)));print('raw first full',F.degrees(),len(F.to_dict()),flush=True);return F
def swap(a):return C.from_dict({(i,k,j):v for (i,j,k),v in a.to_dict().items()})
def sym(a):
 ds=a.to_dict();assert all(ds.get((i,k,j),0)==b for(i,j,k),b in ds.items());new=defaultdict(int);n=max(a.degrees()[1:]);pw={r:[(-1)**j*(comb(r-j,j)+(comb(r-j-1,j-1)if j and r-j-1>=j-1 else 0))for j in range(r//2+1)]for r in range(1,n+1)}
 for(i,j,k),v in ds.items():
  if j<k:continue
  if j==k:new[i,0,k]+=int(v);continue
  for h,c in enumerate(pw[j-k]):new[i,j-k-2*h,k+h]+=int(v)*c
 return so.pos(so.S.T.from_dict(dict(new)))
def divides(z):
 hs=[('gamma',g),('u-v',u-v)]
 for label,s in(('u',u),('v',v)):
  b=1+2*s-s*s;hs.extend((label+t,q)for t,q in(('',s),('-1',s-1),('-2',s-2),('beta',b),('k',4*s-b*(2-s)),('j',4*s**3-12*s*s+3*s+2)))
 out=[]
 for n,h in hs:
  k=0
  while True:
   a,r=divmod(z,h)
   if not r.is_zero():break
   z=a;k+=1
  if k:out.append((n,k))
 return so.pos(z),out
def actual(sh,js,co,A,B):
 f,led=divides(form(js,co,A,B));assert led==[('u',6),('u-1',4),('u-2',2),('ubeta',1),('uk',1),('uj',1)]
 z,r=divmod(f-swap(f),u-v);assert r.is_zero();z,ls=divides(z);assert not ls
 h=sym(z);assert h.degrees()==(79,43,40)and max(j+k for i,j,k in h.to_dict())==43 and len(h.to_dict())==66545
 s0=SS.symmetric(sh);G=SS.symmetric(q.original());return[s0,G,h]
def source():
 js,_=q.m.core(g,u,v);guard=g**4*u**3*(u-1)**2*(u-2)*v**3*(v-1)**2*(v-2);s,r=divmod(js[0]*js[3]-js[1]*js[2],168955354770571264*guard**3);assert r.is_zero();_,co,_=q.cical(g,u,v);A,B=local(g,u);return actual(s,js,co,A,B)
