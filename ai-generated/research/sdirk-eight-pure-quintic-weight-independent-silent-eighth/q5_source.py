"""Original degree-preserving gamma from actual fourth moment and ordinary nodal tests. No W/weight-ratio constraint."""
from pathlib import Path
import sys
root0=Path(__file__).resolve().parent.parent
sys.path.insert(0,str(root0/'sdirk-eight-silent-one-eight-reverse-live-quadratic-T-pure-quintic-silent8-closed'))
sys.path.append(str(root0/'sdirk-eight-pure-cubic-weight-independent-silent-eighth'))
from quintic_model import *
from kfield import NF,common
from flint import fmpq_mat,fmpq_poly
@lru_cache(None)
def kfield():
 idx=[(i,j,0,0,0) for i in range(2) for j in range(3)];Z=t+u;xx=[one]
 for i in range(6):xx.append(red(xx[-1]*Z))
 M=fmpq_mat([[q.to_dict().get(j,0) for q in xx[:6]] for j in idx]);Mi=M.inv()
 def k0(q):
  c=Mi*fmpq_mat([[q.to_dict().get(j,0)] for j in idx]);return fmpq_poly([c[j,0] for j in range(6)])
 n=fmpq_poly([0]*6+[1])-k0(xx[6]);E=NF(n);return E,k0,xx
def ar(z):
 E,k,xx=kfield();return E.tr([k(coeff(z,2,i)) for i in range(z.degrees()[2]+1)])
def ret(a):
 E,k,xx=kfield();z=red(sum((sum((v*x for v,x in zip(q.coeffs(),xx)),zero)*g**i for i,q in enumerate(a)),zero));assert ar(z)==a;return z
def intop(f,h):return red(f.resultant(h,4))
@lru_cache(None)
def go(name):
 (A,B,ha,hb,a,b,c,x,d,k,H4),(S,E2,U,sa,sb,sc,sx),(alpha,beta,Z)=setup(name)
 _ignored,H,K4,DD,T,V,R=regular(name);m=red(alpha*(b-a));Kg=at(K4,4,g*s);Lcg=red(V*m*at(T,4,g*s)*ev(L4,g*s)+H4*at(R,4,g*s));O=quo(Lcg,red((s-A)*(s-B)),4);ord0=[intop(f,h) for f,h in ((H,Kg),(H,O),(Kg,O))];E,_,_=kfield();print('actual pure-quintic fourth polynomial, nodal complement and zero-safe ordinal, source projections',name,[(z.degrees()[2:]) for z in (H,Kg,O)],[z.degrees()[2] for z in ord0],flush=True)
 assert [z.degrees()[2:] for z in (H,Kg,O)]==[(13,0,3),(32,0,4),(31,0,4)] and [z.degrees()[2] for z in ord0]==[148,145,252]
 ra=[ar(v) for v in ord0];G=common(E,ra[0],ra[1],'fourth common γ');G=common(E,G,ra[2],'with ordinal third true equation');ds=common(E,G,[h*i for i,h in enumerate(G) if i],'signed squarefree');G,rr=E.div(G,ds);assert not rr;sv=len(G)-1
 # The original alpha,beta cannot both vanish; the genuine quadratic T has nonzero leading coefficient and true terminal.
 assert gcdg(alpha,beta)==one
 for tag,guard in (('gamma',g),('early A/B difference',b-a),('terminal minus A',x-a),('terminal minus B',x-b),('penultimate minus A',c-a),('penultimate minus B',c-b),('quintic at A',sa),('quintic at B',sb),('quintic at c',sc),('quintic at x',sx),('tail alpha',alpha),('quadratic leading',beta),('regular tail cross',Z)):
  q=common(E,G,ar(guard),tag);G,rr=E.div(G,q);assert not rr
 assert sv==82 and len(G)==68;fs=ret(G);assert fs.degrees()[2]==len(G)-1
 print('pure quintic original derivative-free common spectrum, squarefree before/after physical guards',name,sv,len(G)-1,flush=True)
 return H,Kg,O,fs,T,m
if __name__=='__main__':
 for name in ('star','arithmetic'):go(name)
