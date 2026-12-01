"""Two original low-degree black-free rank-loss equations from the outer cubics and complementary quadratic."""
from pathlib import Path
from importlib.machinery import SourceFileLoader
from functools import reduce
import sys,json,hashlib
D=Path(__file__).resolve().parent;R=D.parent;sys.path.insert(0,str(R/'sdirk-eight-depth-nine-twelve-real-gaussian-diagonals-impossible'));import fixed
so,q,ZZ,Z,F,Q=fixed.so,fixed.q,fixed.ZZ,fixed.Z,fixed.F,fixed.Q
C=ZZ.get(('g','u','v'));g,u,v=C.gens();ff=so.ff
def cut(z):
 xs=[g,u-v]
 for s in(u,v):
  b=1+2*s-s*s;xs.extend((s,s-1,s-2,b,4*s-b*(2-s),4*s**3-12*s*s+3*s+2))
 for h in xs:
  while True:
   w,r=divmod(z,h)
   if not r.is_zero():break
   z=w
 return so.pos(z)
def form(p,d,h,sm):
 a=70*h*h-p[2]*d[2];return[-140*h*h-p[1]*d[2]-p[2]*d[1]+sm*a,a]
def cross(a,b):return[a[(i+1)%3]*b[(i+2)%3]-a[(i+2)%3]*b[(i+1)%3]for i in range(3)]
def orig():
 pf,df,hf=q.cq(g,u,False);pr,dr,hr=q.cq(g,v,True);f=form(pf,df,hf,3*g*(1+u));h=form(pr,dr,hr,3*(1-g*(1+v)))
 r=cross(cross(pf,dr),cross(pr,df));H=cut(f[0]*h[1]-f[1]*h[0]);T=cut(2*f[1]*h[1]*r[0]-(f[0]*h[1]+f[1]*h[0])*r[1]+2*f[0]*h[0]*r[2]);z=[so.S.symmetric(y)for y in(fixed.clock(),q.original(),H,T)]
 assert [w.degrees()for w in z]==[(42,18,18),(16,15,14),(9,6,6),(19,14,14)];assert [max(a+b for _,a,b in w.to_dict())for w in z]==[18,15,6,14]
 return z
def subst(z):
 ds=z.degrees();n=ds[0];r={};ctx=ZZ.get(('s','p'))if len(ds)==3 else None
 for k,c in z.to_dict().items():r[k[1:]]=r.get(k[1:],0)+int(c)*6**(n-k[0])
 return ctx.from_dict(r)if ctx else Z([r.get((i,),0)for i in range(ds[1]+1)])
def project(z,alt=False):
 S,G,E,T=z;A,B=[so.lift(E,h,alt)for h in(G,S)];g,s=so.S.A.gens();coef,ls=A.factor();x=sorted([(h,e)for h,e in ls],key=lambda a:a[0].degrees());assert[(h.degrees(),e)for h,e in x]==[((1,0),8),((12,0),2),((90,42),1),((100,48),1)];assert so.pos(x[0][0])==g
 d=so.pos(x[1][0]);assert d==so.S.A.from_dict({(i,0):c for i,c in enumerate(fixed.diagram())if c});m=[so.pos(h)for h,k in x[2:]]
 R0,r=divmod(B,g**36);assert r.is_zero()and R0.degrees()==(342,108)and not(R0%g).is_zero();R0=so.pos(R0)
 for p in z:
  v=subst(p);assert sum(c*4**(i+j)for(i,j),c in v.to_dict().items())==0
 for p in m:assert not subst(p)(4)
 print('true original E/G projection: gamma^8 D12^2 M(90,42) M(100,48); E/S exact gamma^36 removal, remaining (342,108); both planes retain common true-polynomial section (1/6,4,4)',flush=True)
 return m,R0
