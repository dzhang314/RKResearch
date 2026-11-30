"""Universal original three-variable fourth/fifth/sixth envelope with four distinct silent head clocks."""
from pathlib import Path
import sys,itertools
ROOT0=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT0.parent/'sdirk-eight-undetected-five-active-ordinary-noncubic-fifth-eighth'))
from original import *
from sections import ev
from flint import fmpz_mod_poly_ctx
from collections import Counter
def conjugate(a):
 return Y.from_dict({e:q*(-1)**e[0] for e,q in a.to_dict().items()})
def divide(a,b):
 h=conjugate(b);n=rd(a*h);d=rd(b*h);assert d.degrees()[0]==0;q,r=divmod(n,d);assert not r and rd(q*b)==a;return q
@lru_cache(None)
def six(fr):
 (E,G,PA,PT,J5,J,rs),(A,B,m,ha,hb,H,d,ra,rt,ell,a1,b1)=geometry(fr);Z=rr;qH=Az(H,4,yy);N=rd((yy-A)*(yy-B)*(yy-ss));LZ=el(gg*Z,iY)[1];M=[rd(d*z) for z in (Z-1,Z**2/2-Z,Z**3/3-Z*Z,Z**4/4-Z**3)];M[3]=rd(M[3]+rt*LZ);res=lambda p:rd(sum(cz(p,5,j)*v for j,v in enumerate(M)));F0=rd(res(qH)-ra*LZ);F1=res(N)
 re=lambda f,g:rd(cz(f,5,0)*cz(g,5,1)-cz(f,5,1)*cz(g,5,0));sg=[re(PA,PT),rd(re(PA,G)+re(E,PT)),re(E,G)]
 S=[divide(o,d) if o else o for o in sg];P=rd(S[0]*F1**2-S[1]*F0*F1+S[2]*F0**2);print('generic nonzero head; true sixth projection after d compensation',fr,P.degrees(),[a.degrees() for a in S],'F0,F1',[a.degrees() for a in (F0,F1)],flush=True)
 return (E,G,PA,PT),(A,B,m,ha,hb,H,d,ra,rt),F0,F1,P
def rm(ty,p,v):
 C=nmod_mpoly_ctx.get(('g','z','s','y'),p);D={}
 for (i,u,g,z,s,y),a in ty.to_dict().items():
  assert u==0;c=(g,z,s,y);D[c]=(D.get(c,0)+int(a.p)*pow(int(a.q),-1,p)*v**i)%p
 return C.from_dict(D)
def atgamma(m,p,v,e):
 h=nmod_poly([],p);x=nmod_poly([0,1],p)
 for (i,u,g,z,s,y),a in m.to_dict().items():
  assert u==z==s==0;h+=int(a.p)*pow(int(a.q),-1,p)*v**i*int(e)**y*x**g
 return h

PPL=[(20353,(2922,17431)),(28921,(6095,22826))]
CPL=[(38833,(11785,27048)),(39503,(14094,25409))]
