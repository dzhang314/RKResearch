"""Original two calibration matrices, guard-only symmetric primitive inputs, and plane projections."""
from pathlib import Path
from importlib.machinery import SourceFileLoader
from flint import fmpz_mpoly_ctx as ZZ,fmpz_poly as Z,fmpz_mod_mpoly_ctx as MC,nmod_poly as F
from functools import reduce
from math import prod
D=Path(__file__).resolve().parent;V=SourceFileLoader('verticalRankInputs',str(D.parent/'sdirk-eight-depth-nine-rank-loss-three-vertical-curves/source.py')).load_module()
def clean(z,g,u,v):
 f=z//z.content()
 for s in (g,u,v,1+2*u-u*u,1+2*v-v*v,4*u-(1+2*u-u*u)*(2-u),4*v-(1+2*v-v*v)*(2-v),4*u**3-12*u*u+3*u+2,4*v**3-12*v*v+3*v+2):
  while True:
   t,r=divmod(f,s)
   if not r.is_zero():break
   f=t
 if f.leading_coefficient()<0:f=-f
 return f
def inputs():
 C=ZZ.get(('g','u','v'));g,u,v=C.gens();_,cf,_=V.q.cical(g,u,v);cf=[clean(x,g,u,v)for x in cf];assert [w.degrees()for w in cf]==[(6,8,3),(6,3,8),(10,5,8),(10,8,5)]
 sym=lambda t:C.from_dict({(i,k,j):a for(i,j,k),a in t.to_dict().items()})
 assert cf[1]==sym(cf[0])and cf[3]==sym(cf[2]);E=[]
 for a,b in [cf[:2],cf[2:]]:
  h,t=divmod(a-b,u-v);assert t.is_zero();E.extend([V.symmetric(a+b),V.symmetric(h)])
 assert [a.degrees()for a in E]==[(6,8,5),(6,7,5),(10,8,6),(10,7,6)]
 return E,V.inputs()[:4]
def projected(E,H):
 pol=V.inner(E[0],E[1]);C=pol.context();g,s=C.gens();k,fac=pol.factor();assert sorted((f.degrees(),e)for f,e in fac)==[((1,0),1),((1,0),3),((4,3),1),((52,28),1)];v=[f for f,e in fac if f.degrees()[1]];small=next(f for f in v if f.degrees()==(4,3));main=next(f for f in v if f.degrees()==(52,28))
 assert pol==k*g**3*(4*g-1)*small*main
 W=[V.inner(a,b)for a,b in [(E[0],H[0]),(E[1],H[0]),(E[0],H[1]),(E[1],H[1])]];assert [w.degrees()for w in W]==[(134,72),(134,63),(192,96),(192,84)]
 def ev(f):return sum(int(a)*4**int(j)*6**(int(f.degrees()[0])-int(i))for(i,j),a in f.to_dict().items())
 assert not ev(main)and all(not ev(x)for x in W)
 return small,main,W
def prime(p,C,W):
 M=MC.get(('g','s'),p);w=lambda f:M.from_dict({k:int(v)%p for k,v in f.to_dict().items()});c=w(C);assert c.degrees()==C.degrees();x=w(W[0]);rr=[]
 for h in W:
  y=w(h);assert y.degrees()==h.degrees();r=c.resultant(y,1);a=r.to_dict();rr.append(F([int(a.get((i,0),0))for i in range(r.degrees()[0]+1)],p))
 return rr
