from pathlib import Path
import sys
d=Path(__file__).resolve().parent.parent;sys.path.insert(0,str(d/'sdirk-eight-quadratic-pure-cubic-arithmetic-six-seven-exceptional-fourth'))
from arithmetic_head import *
from flint import fmpq_poly,nmod_poly
from time import perf_counter as cl
def geom(front):
 A,B,ha,hb,H,D,S,L,F,dd,P2,M,MT,U,Pa,F2,St,Q,J,RR=buildall(front)
 return A,B,H,D,S,L,F,dd,P2,M,MT,U,Pa,F2,St,Q,J,RR
@lru_cache(None)
def starback(front,ix):
 A,B,H,D,S,L,F,dd,P2,M,MT,U,Pa,F2,St,Q,J,RR=geom(front)
 z={2:A,3:B,4:s}[ix];at=lambda f,t0:ev(f,0,t0);Ft=at(F,g);C=g-1+y;G=red((g-z)*at(S,C)*Ft-(2-y**2)*(C-z)*St*at(F,C));P=exact(G,y-1);assert P.degrees()[0]==4
 p=[op(P,0,j) for j in range(5)];Z=red(p[4]*p[1]**2-p[2]*p[1]*p[3]+p[0]*p[3]**2)
 # Star evaluation at opposite displacements always factors t-s, t-S etc on some pegs.
 cv=[('t+1',g+1),('s-A',s-A),('s-B',s-B),('t-A',g-A),('t-B',g-B),('t-s',g-s),('H4',H),('S(A)',at(S,A)),('S(B)',at(S,B)),('S(s)',at(S,s)),('S(t)',St),('T(t)',Ft),('F2',F2),('D(s)',D)]
 for lab,h in cv:
  Z,k=polyred(Z,red(h))
  if k:print('rear incidence true cut',front,ix,lab,k,flush=True)
 print('star rear curve',front,ix,Z.degrees()[:4],len(Z),flush=True)
 return Z
def heads(front,mode):
 A,B,H,D,S,L,F,dd,P2,M,MT,U,Pa,F2,St,Q,J,RR=geom(front)
 if front=='star':
  if mode=='gap':u,vv,h=3*s-1,I*2,M
  else:u,vv,h=-op(Pa,0,0),op(Pa,0,1),P2
  h=evalratio(h,u,vv);h=polyred(polyred(h,s-A)[0],s-B)[0]
 else:
  assert mode=='total'
  h=ress(Q,M,0);h=polyred(polyred(h,s-A)[0],s-B)[0];u=vv=O
 return h,u,vv

from flint import fmpq_poly as P
def strip(x):
 ids={k[3] for k in x.to_dict()};assert len(ids)==1
 return x if ids=={0} else red(x*v/2)
def unip(x):
 d=x.to_dict();return P([d.get((0,0,j,0,0),0) for j in range(x.degrees()[2]+1)])
def diffit(S,K2,top,bot):
 z=O;m=K2.degrees()[0]
 for k in range(m+1):
  for j in range(k):
   a=red(op(K2,0,k)*op(S,0,j)-op(K2,0,j)*op(S,0,k))
   if not a:continue
   for i in range(k-j):z+=red(a*y**(k-1-i)*top**(j+i)*bot**(m-1-j-i))
 return red(z)
def evodd(q):
 c=[op(q,0,j) for j in range(5)]
 return red(c[4]*c[1]**2-c[2]*c[1]*c[3]+c[0]*c[3]**2)
@lru_cache(None)
def weightfront(mode):
 A,B,H,D,S,L,F,dd,P2,M,MT,U,Pa,F2,St,Q,J,RR=geom('star');ha=(A-1)/2;hb=(B-1)/2
 at=lambda f,t0:ev(f,0,t0);f,top,bot=heads('star',mode)
 fa=red(at(S,A)*at(L,A)*inv(ha)**2);fb=red(at(S,B)*at(L,B)*inv(hb)**2)
 R1=red(-dd**2*((B-y)*fa+(y-A)*fb)*inv(red(B-A)))
 K1=exact(red(F**2*L+S*R1),(y-A)*(y-B));k2=exact(red(St*K1-at(K1,g)*S),y-g)
 w4=diffit(S,k2,top,bot)
 print('raw weighted quartet',mode,w4.degrees()[:4],len(w4),flush=True)
 G=[('a',s-A),('b',s-B),('t-a',g-A),('t-b',g-B),('t-s',g-s),('t+1',g+1),('Trho',F2),('Hs',H),('St',St),('Sy',evalratio(S,top,bot)),('bot',bot),('y-a',top-A*bot),('y-b',top-B*bot),('y-s',top-s*bot),('y-t',top-g*bot)]
 for lab,h in G:
  w4,z=polyred(w4,red(h))
  if z:print('weighted quartic cut',mode,lab,z,flush=True)
 return f,top,bot,w4,G
def wstar(mode):
 f,top,bot,w4,guards=weightfront(mode);z=evodd(ev(w4,0,g-1+y))
 print('raw star ordinary pair',mode,z.degrees()[:3],flush=True)
 for lab,h in guards:
  z,j=polyred(z,red(h))
  if j:print('pair true cut',lab,j,flush=True)
 return z

@lru_cache(None)
def arback(front,ix):
 A,B,H,D,S,L,F,dd,P2,M,MT,U,Pa,F2,St,Q,J,RR=geom(front);z={2:A,3:B,4:s}[ix];at=lambda f,t0:ev(f,0,t0);Ft=at(F,g);w0=g-z;k=1+2*y-y*y
 G=red(w0*at(S,g-y)*Ft-k*(g-y-z)*St*at(F,g-y));G=exact(G,y);yy=2*y;hr=-2+y+4*y*y-y**3
 Pdiff=exact(red(ev(G,0,yy)-G),y)
 T=red(hr*Pdiff-2*(3*y-2)*(w0-2*y)*St*at(F,g-2*y))
 if front=='star' and ix==4:G,T=map(strip,(G,T))
 print('two arithmetic ratio polynomials y,s,t',G.degrees()[:3],T.degrees()[:3],flush=True)
 Z=ress(G,T,0)
 cv=[('t+1',g+1),('s-A',s-A),('s-B',s-B),('t-A',g-A),('t-B',g-B),('t-s',g-s),('H4',H),('S(A)',at(S,A)),('S(B)',at(S,B)),('S(s)',at(S,s)),('S(t)',St),('T(t)',Ft),('F2',F2),('D(s)',D)]
 for lab,h in cv:
  Z,q=polyred(Z,red(h))
  if q:print('real ratio cuts',lab,q,flush=True)
 print('arithmetic rear mandatory ratio plane',front,ix,Z.degrees()[:3],len(Z),flush=True)
 return Z
def ward(mode):
 f,top,bot,w4,guards=weightfront(mode);p=strip(ev(w4,0,g-y));q=exact(red(ev(p,0,2*y)-p),y);z=ress(p,q,0)
 print('raw arithmetic ordinary pair',mode,z.degrees()[:3],len(z),flush=True)
 for lab,h in guards:
  z,j=polyred(z,red(h))
  if j:print('pair true cut',lab,j,flush=True)
 return z
