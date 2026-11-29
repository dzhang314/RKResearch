"""Original one-shared pure-cubic head and both true early hole exclusions."""
from pathlib import Path
import argparse,sys
from functools import lru_cache
sys.dont_write_bytecode=True
ap=argparse.ArgumentParser();ap.add_argument('--graph',type=Path,default=Path(__file__).resolve().parent.parent/'sdirk-eight-silent-one-eight-reverse-live-quadratic-T-arithmetic-fifth-cross-zero');args=ap.parse_args()
sys.path.insert(0,str(args.graph));from fifth_graph import geometry
from flint import fmpq as R,fmpq_mpoly_ctx,nmod_poly
from itertools import product
ctx=fmpq_mpoly_ctx.get(('y','s','g','v','w'));y,s,g,v,w=ctx.gens();O=ctx.constant(0);I=ctx.constant(1)
def red(f):return ctx.constant(f) if isinstance(f,(int,R)) else (f%(v*v-2))%(w*w-15)
def op(f,k,e):return ctx.from_dict({q[:k]+(0,)+q[k+1:]:a for q,a in f.to_dict().items() if q[k]==e})
def ev(f,k,x):
 h=O
 for i in range(f.degrees()[k],-1,-1):h=red(h*x+op(f,k,i))
 return h
def conj(f,i):return ctx.from_dict({k:a*(-1)**k[i] for k,a in f.to_dict().items()})
def inv(f):
 assert f and f.degrees()[:3]==(0,0,0)
 c=red(conj(f,3)*conj(f,4)*conj(conj(f,3),4));n=red(c*f);assert len(n)==1 and n.degrees()==(0,0,0,0,0);return red(c/n.to_dict()[(0,0,0,0,0)])
def exact(f,h):
 # These head divisors are monic in the eliminated clock, whose variable is lexically first.
 q,r=divmod(f,h);q=red(q);r=red(r);assert not r and red(q*h)==f;return q
def src(f):
 assert all(not(j or z) for i,j,gg,z,ss,yy in f.to_dict())
 return ctx.from_dict({(yy,ss,gg,i,0):a/R(2)**i for (i,j,gg,z,ss,yy),a in f.to_dict().items() if not j+z})
def ress(f,h,k):return red(f.resultant(h,k))
def ggcd(f,h):
 def mm(a):return red(a*inv(op(a,2,a.degrees()[2])))
 while h:f,h=h,red(f%mm(h))
 return mm(f)
def mmon(f):return red(f*inv(op(f,2,f.degrees()[2])))
rs=(I/2,(5+w)/10,(5-w)/10)
@lru_cache(None)
def build(name,j):
 (Ea,Et,Pa,Pt,Q5,J,rs0),(A,B,m,ha,hb,H,D,*_)=geometry(name)
 Ea,Et,Pa,Pt,A,B,ha,hb,H,D=map(src,[Ea,Et,Pa,Pt,A,B,ha,hb,H,D])
 r=rs[j];Q=lambda x:red(x*x+(r-R(3,2))*x+r*r-R(3,2)*r+R(3,5))
 lin=lambda x:red(((B-x)*Q(g*A)*inv(ha)+(x-A)*Q(g*B)*inv(hb))*inv(red(B-A)))
 Ls,Ly=lin(s),lin(y);e2=red((s-A)*(s-B));F=exact(red(Ls*H-Q(g*s)),e2)
 Fy=ev(F,1,y);Up=exact(red(Fy-F),y-s);Hy=ev(H,1,y)
 U,V=[red(P*Ly-E*Up) for P,E in ((Pa,Ea),(Pt,Et))]
 assert F.degrees()[:3]==(0,2,2) and U.degrees()[0]==V.degrees()[0]==2
 # True fourth hole: g=r/s is finite, H4(s)=0; fifth is not the single shared root.
 hm=red(H*inv(op(H,1,3)));assert op(hm,1,3)==1 and op(hm,1,0)
 cc4=[]
 for P,E in ((Pa,Ea),(Pt,Et)):
  a=red((y-s)*P*Ly-E*Fy)
  d0=a.degrees()[2]
  z0=red(sum((op(a,2,l)*r**l*s**(d0-l) for l in range(d0+1)),O))
  z0=red(z0%hm);assert z0.degrees()[0]==3
  cc4.append(z0)
 rr4=red(ress(*cc4,0)%hm);sg4=ress(hm,rr4,1);assert sg4 and sg4.degrees()[:3]==(0,0,0)
 print('original fourth-hole: full 3 by 3 tap resultant is a unit in K[s]/H4; nonzero exact norm, coefficient count',len(sg4),flush=True)
 print('sources',name,j,'head,divided true nonhole fifth pair',F.degrees()[:3],U.degrees()[:3],V.degrees()[:3],flush=True)
 G0=[]
 for P,E in ((Pa,Ea),(Pt,Et)):
  f=red((y-A)*(y-B)*(y-s)*P-E*Hy);d=f.degrees()[0];ff=red(sum((op(f,0,k)*r**k*g**(d-k) for k in range(d+1)),O))
  G0.append(ff)
 R0,R1=[ress(F,h,1) for h in G0];HH=ggcd(R0,R1)
 assert HH==g**2 and R0.degrees()[2]==R1.degrees()[2]==22
 print('original fifth-hole projections both degree 22; exact monic gamma gcd is g^2',flush=True)
 F5=ress(U,V,0);N=ress(F,F5,1)
 assert F5.degrees()[:3]==(0,9 if name=='star' else 11,24) and N.degrees()[2]==(66 if name=='star' else 70)
 N=mmon(N);Dg=N.degrees()[2]
 # All are genuine units at a diagram with exactly one shared root, including at a silent early stage.
 x=1-g;guards=[('g',g),('a-r',red(g*A-r)),('b-r',red(g*B-r)),('Q(a)',Q(g*A)),('Q(b)',Q(g*B)),('affine slope',op(Ly,0,1)),('x-r',x-r),('Q(x)',Q(x)),('x-a',x-g*A),('x-b',x-g*B),('second common factor',ress(Ly,Q(g*y),0))]
 cuts=[]
 for label,z0 in guards:
  h=ggcd(N,z0)
  while h.degrees()[2]>0:
   e=0
   while True:
    q,vv=divmod(N,h);vv=red(vv)
    if vv:break
    old=N;N=red(q);assert red(N*h)==old;e+=1
   cuts.append((label,h.degrees()[2],e));h=ggcd(N,z0)
 nd=ggcd(N,N.derivative(2));NF=exact(N,nd);assert ggcd(NF,NF.derivative(2))==1
 print('regular head original plane and finite gamma grades',F5.degrees()[:3],Dg,'paid diagonal factors (label,degree,exponent)',cuts,'repetition removal',nd.degrees()[2],'retained',NF.degrees()[2],flush=True)
 return F,U,V,F5,NF
if __name__=='__main__':
 for name,j in product(('star','arithmetic'),range(3)):build(name,j)
