"""Independent arithmetic rear, middle silence, on the coprime mixed-quartic gap front."""
from pathlib import Path
import sys,os
sys.dont_write_bytecode=True
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'sdirk-eight-quadratic-coprime-mixed-quartic-star-gap-reflected-reconstruction'))
from verify import *
@lru_cache(None)
def geom():
 A,B,H,C,L,Y,E,D,e,z,TC,TL,FC,FL,S,T,bs=head();W,N=middle();u=y;k=1+2*u-u*u;cc=g-u;dd=g-2*u;Su=lambda z:ev(S,0,z);Tu=lambda z:ev(T,0,z)
 J=div(rv(ev(W,0,g-y)-ev(W,0,g)),y);a,b,c,d=[op(J,0,j) for j in (3,2,1,0)];I0=scalar(rv(343*a*a*d*d-182*a*b*c*d+36*a*c**3+36*b**3*d-8*b*b*c*c));ro=-2+u+4*u*u-u**3;jo=2+3*u-12*u*u+4*u**3
 raw=rv(ro*Su(dd)*Tu(cc)*Tu(g)+2*jo*Su(cc)*Tu(dd)*Tu(g)-k*jo*Su(g)*Tu(cc)*Tu(dd));B2=scalar(div(div(raw,u*u),D**2));J2=div(rv(ev(J,0,2*y)-J),y)
 print('arithmetic middle input degrees',[(a.degrees()[:3]) for a in (N,I0,J,J2,B2)],flush=True);return N,I0,J,J2,B2
@lru_cache(None)
def orig():
 F,P,*_=geom();z=proj(F,P,'arithMiddle');aa=z.factor()[1];print('arithmetic middle true original fourth spectrum',z.degree(),[(n.degree(),m) for n,m in aa],flush=True);return aa
if __name__=='__main__':orig()
