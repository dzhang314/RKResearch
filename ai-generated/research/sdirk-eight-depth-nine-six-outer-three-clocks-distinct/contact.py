"""Collision of normalized opening sites: the two remaining linear forms and original clock Segre."""
from pathlib import Path
from importlib.machinery import SourceFileLoader
from flint import fmpz_mpoly_ctx as CZ,fmpz_poly as Z,fmpq_poly as Q,nmod_poly as F
from functools import reduce
from math import prod
from hashlib import sha256
import sys,json
D=Path(__file__).resolve().parent;R=D.parent
sys.path.insert(0,str(R/'sdirk-eight-depth-nine-regular-half-diagonal-impossible'));import half
S,q,T,U,V,sy,pos=half.S,half.q,half.T,half.U,half.V,half.sy,half.pos;ft=half.ft
roles=[(0,1),(0,2),(1,1),(1,2),(2,2)]
places=[[(1013,726),(1021,622)],[(1009,402),(1021,298)],[(1009,349),(1013,885)],[(1009,662),(1019,726)],[(1031,261),(1033,999)]]
def dg(p):return sha256(repr(list(map(int,p))).encode()).hexdigest()
def axis(i,j):
 D=2+i*U+j*V;xx=1+i*U
 def leg(y):x=xx+y;return 70*x**4-140*x**3*D+90*x*x*D**2-20*x*D**3+D**4
 def side(s,k,reverse):
  eta=1+2*s-s*s;k0=4*s-eta*(2-s);j0=4*s**3-12*s*s+3*s+2;den=k0*eta*j0;zz=[den,k0*eta*eta*j0,-eta*eta*j0*j0];ii=[den,k0*j0,-k0*k0];ys=[((k-t)if reverse else(t-k))*s for t in range(3)];nod=[leg(x)for x in ys];d=[];p=[]
  for a in(1,2):
   b=[(-ys[(t+1)%3]-ys[(t+2)%3]if a==1 else 1)*(1,-2,1)[t]for t in range(3)];d.append(sum(x*y for x,y in zip(b,zz)));p.append(sum(x*y*z for x,y,z in zip(b,ii,nod)))
  return p,d,2*s*s*den,[(T.constant(1),T.constant(1)),(eta,T.constant(1)),(-eta*j0,k0)][k]
 a,b,h,(n,d)=side(U,i,False);c,e,k,(w,z)=side(V,j,True);N=leg(T.constant(0))*d*z;D0=n*w
 A=[h*x*D0-k*y*N for x,y in zip(c,b)];B=[k*x*D0-h*y*N for x,y in zip(a,e)]
 pol=A[0]*B[1]-A[1]*B[0];return realcut(pol,[D])
def realcut(z,ext):
 H=[U,V,U-V,*ext]
 for s in(U,V):
  b=1+2*s-s*s;H.extend([s-1,s-2,b,4*s-b*(2-s),4*s**3-12*s*s+3*s+2])
 for h in H:
  if sum(h.degrees())==0:continue
  while True:
   p,x=divmod(z,h)
   if not x.is_zero():break
   z=p
 return pos(z)
def clock():
 K=CZ.get(('g','u','v'));g,u,v=K.gens();co,_=q.m.core(g,u,v);h=g**4*u**3*(u-1)**2*(u-2)*v**3*(v-1)**2*(v-2);a,r=divmod(co[0]*co[3]-co[1]*co[2],168955354770571264*h**3);assert r.is_zero()and a.degrees()==(42,18,18);return a
def enter(S,i,j):
 D=(2+i*U+j*V);tab={}
 for (k,a,b),v in S.to_dict().items():tab.setdefault(int(k),{})[a,b]=v
 s=sum(T.from_dict(pol)*D**(42-k)for k,pol in tab.items());return realcut(s,[D])
