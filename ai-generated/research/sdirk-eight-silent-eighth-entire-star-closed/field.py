"""Polynomial arithmetic over K=Q(t,u) and its complete gamma quotients."""
from pathlib import Path
import sys
sys.dont_write_bytecode=True
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'sdirk-eight-silent-eighth-star-monic-nodal-component'))
from monic import *
def dgdiv(F,G):
 ix=2;n=G.degrees()[2];iv=inv_constant(coeff(G,2,n));Q0=zero
 while F and F.degrees()[2]>=n:
  k=F.degrees()[2];v=red(coeff(F,2,k)*iv)*g**(k-n);Q0+=v;F=red(F-v*G)
 return Q0,F
def mon(P):return red(P*inv_constant(coeff(P,2,P.degrees()[2])))
def kgcd(F,G):
 while G:_,R=dgdiv(F,G);F,G=G,mon(R) if R else zero
 return mon(F)
def minv(F,G):
 r,s0=F,G;u0,v0=one,zero
 while s0:
  q,v=dgdiv(r,s0);r,s0,u0,v0=s0,v,v0,red(u0-q*v0)
 assert r.degrees()[2]==0
 return dgdiv(red(u0*inv_constant(r)),G)[1]
def alg(G):
 mod=lambda h:dgdiv(h,G)[1]
 def sd(F,V): # monic V in s over the gamma algebra
  n=V.degrees()[4];Q0=zero;assert coeff(V,4,n)==1
  while F and F.degrees()[4]>=n:
   k=F.degrees()[4];u=coeff(F,4,k)*s**(k-n);Q0+=u;F=mod(red(F-u*V))
  return Q0,F
 return mod,sd
def setup():
 N,J,*_=full();Sm=C.from_dict({(0,j,k,0,l):Q(a,b) for j,k,l,a,b in small});big=qdiv(N,Sm)
 m,gg,(A,B,H,x,q,c),D,E,P=cal();a=g*A;b=g*B
 ha,hb=shrink(geometry('star')[1][3]),shrink(geometry('star')[1][4])
 def Lt(e):return red(((g*B-e)*ev(L4,a)*inv_constant(ha)+(e-g*A)*ev(L4,b)*inv_constant(hb))*inv_constant(red(B-A)))
 k=red(1+2*u-u*u);P9=mon(red(k*Lt(c)*ev(L4,x)-2*Lt(x)*ev(L4,c)))
 F4=kgcd(coeff(big,4,12),coeff(J,4,21));print('LC gcd gamma degree',F4.degrees()[2],flush=True)
 # Remove only common g factors from F4 as a *source field* search.
 while not F4%g:F4=F4//g
 print('LC nonzero gamma degree',F4.degrees()[2],'poly',str(F4)[:450],flush=True)
 return big,J,P9,F4,Lt
