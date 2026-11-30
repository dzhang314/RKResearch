"""Regular physical star-gap, all four head pegs ordinary: the genuine quiet-eighth cubic and amplitude, without terminal weight equality."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'sdirk-eight-quadratic-coprime-mixed-quartic-star-gap-reflected-reconstruction'))
from star_basis import *
from projectors import proj,modproj
@lru_cache(None)
def planes():
 A,B,H,C,L,Y,E,D,e,z,TC,TL,FC,FL,S,T,bs=head();W,N=middle();F=ev(W,0,g);phi=y**3-4*y**2-y+2;J=div(rv(ev(W,0,g-y)-F),y);stag=lambda x:ev(S,0,x);ttag=lambda x:ev(T,0,x);rr=rv(2*stag(g-y)*ttag(g)-(1+2*y-y*y)*stag(g)*ttag(g-y))
 # These are genuine physical units on the nonzero regular shape.
 guards=[('H4',H),('headE',ev(E,0,s)),('fifthE',ev(E,0,Y)),('fifth-fourth',Y-s),('U',g+1),('e',e),('z',z),('FC',FC),('FL',FL),('lcT',op(T,0,2)),('resultantST',rv(S.resultant(T,0))),('S(t)',stag(g)),('T(t)',ttag(g))]
 def strip(q):
  l=[]
  for n,h in guards:
   d=q.gcd(h)
   while sum(d.degrees())>0:q=div(q,d);l.append((n,d.degrees()[1:3]));d=q.gcd(h)
  return scalar(q),l
 outs=[]
 for name,zz in [('F',F),('gap',J),('amp',rr)]:
  D0=rv(zz%phi);R=rv(phi.resultant(D0,0)) if name!='F' else F;h,paid=strip(R);outs.append(h);print('proper regular star gap true quiet eighth plane',name,D0.degrees()[:3],h.degrees()[1:3],paid,flush=True)
 return outs,guards
def mp(p=65537):
 Q,gs=planes();F,A,B=Q
 Z=[modproj(F,q,p,0,'starquiet8'+str(j)) for j,q in enumerate((A,B))];G=Z[0].gcd(Z[1]);print('true fourth modular terminal split ledger',p,[z.degree() for z in Z],G.degree(),[(q.degree(),j) for q,j in G.factor()[1]],flush=True)
if __name__=='__main__':mp()
