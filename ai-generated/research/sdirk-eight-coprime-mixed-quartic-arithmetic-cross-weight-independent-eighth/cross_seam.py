"""Fixed arithmetic-head fifth seam J=0 in the irreducible real literal tower. No silent-eighth rear data."""
import os,sys
from pathlib import Path
sys.dont_write_bytecode=True
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'sdirk-eight-quadratic-coprime-mixed-quartic-star-gap-reflected-reconstruction'))
from star_basis import *
@lru_cache(None)
def head0():
 (Ea,Et,Pa,Pt,Q5,J,rs),gg=geometry('arithmetic');A,B,m,ha,hb,H,D,Ra,Rt,ell,*_=map(src,gg);G=g+1;hom=lambda q:rv(sum((op(src(q),2,k)*G**(4-k) for k in range(5)),O));Ea,Et,Pa,Pt,Q5=map(hom,(Ea,Et,Pa,Pt,Q5));J=src(J);rr=src(rs);end=6+2*v-s;P=ev(J,0,end);p=rv(P*inv(op(P,1,3)));assert op(p,1,3)==1 and p.degrees()[0]==0
 conj=lambda q:rv(q.compose(y,s,g,-v,w));n=rv(p*conj(p));print('arithmetic J=0 head cubic',p,flush=True);print('primitive rational fourth clock factors',[(z.degrees()[1],i,str(z)) for z,i in n.factor()[1]],flush=True)
 E3=rv((y-A)*(y-B)*(y-s));print('fifth cross seam coefficient exact',div(rr,rv(s+y-6-2*v)),flush=True);print('fourth/fifth compare source -- E,P,E,P',[(q.degrees()[:3]) for q in (Ea,Pa,Et,Pt)],flush=True);return p,end,A,B,m,ha,hb,H,Ea,Et,Pa,Pt,E3,D,Ra,Rt
if __name__=='__main__':head0()
