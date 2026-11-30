"""Independent exact characteristic-zero Bezout for the three possible padded fifth repeats, prior to all divisions by early fifth gaps."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'sdirk-eight-undetected-five-active-ordinary-fourth-sixth-eighth'))
from legendre import *
from hashlib import sha256
def repeats(fr,bind=None):
 V=Field(fr);R=V.red;E,G=geometry(fr)[0][:2];A,B=V.o[:2]
 for name,e in zip(('second','third','fourth'),(A,B,ss)):
  a,b=[R(Az(s,5,e)) for s in (E,G)];p,q=a,b
  ca,cb,da,db=iY,zY,zY,iY
  while q:
   h,r=V.div(p,q,2);p,q=q,r;ca,cb=cb,R(ca-h*cb);da,db=db,R(da-h*db)
  assert p.degrees()[2]==0;ic=V.inv(p);u,v=R(ca*ic),R(da*ic);assert R(u*a+v*b)==1
  if bind is not None:bind(fr,name,V,a,b,u,v)
  # Identity in the original Q(v)[s]/(fourth cubic)[g], without a selected proof prime or a denominator involving g.
  print('exact original repeated-fifth unit',fr,name,[z.degrees()[2] for z in (a,b,u,v)],sha256(repr([sorted(z.to_dict().items()) for z in (a,b,u,v)]).encode()).hexdigest(),flush=True)
if __name__=='__main__':
 for fr in ('star','arithmetic'):irreducible(fr);repeats(fr)
