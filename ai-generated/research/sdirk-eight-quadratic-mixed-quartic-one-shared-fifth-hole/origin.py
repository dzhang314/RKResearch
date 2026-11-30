"""One genuine ordinary common root at physical fifth; four/fifth readings without continuation at that root."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'sdirk-eight-coprime-mixed-quartic-arithmetic-rank-weight-independent-eighth'))
from rk8_rank_shape import *
from rk8_rank_syl import syl
@lru_cache(None)
def rows(front):
 dg,gg=geometry(front);A,B,m,ha,hb=map(lambda x:cv(src(x)),gg[:5]);hh=cv(ev(src(gg[5]),1,y),True);H=sub(hh,0,s0);HY=sub(hh,0,Y);G=g+1;U=t0+1
 hom=lambda a:cv(rv(sum((op(src(a),2,i)*G**(4-i) for i in range(5)),O)))
 Ea,Et,Pa,Pt,Q5=map(hom,dg[:5]);E3=red((Y-A)*(Y-B)*(Y-s0));z0,z1=[red(E3*p-e*HY) for p,e in ((Pa,Ea),(Pt,Et))]
 C=X**3-3*U*X*X/2+3*U*U*X/5-U**3/20;P=X**4-2*U*X**3+9*U*U*X*X/7-2*U**3*X/7+U**4/70
 q=lin(red(sub(P,0,Y)*C-sub(C,0,Y)*P),0,Y)
 l=red(((B-X)*sub(q,0,A)*inv0(ha)+(X-A)*sub(q,0,B)*inv0(hb))*inv0(B-A));F=red(H*sub(l,0,s0)-sub(q,0,s0))
 for x in (A,B):F=lin(F,2,x)
 phi=X**3-4*X*X-X+2;k=1+2*X-X*X;a=red(2*sub(q,0,t0-X)*sub(l,0,t0)-k*sub(q,0,t0)*sub(l,0,t0-X));G=syl(phi,a,red,coef,0)
 ra,rt=[cv(src(z)) for z in gg[7:9]]
 if max(ra.degrees()[2],rt.degrees()[2])==0:
  assert ra==ii/4 and rt==ii/4
 else:
  z=syl(ra,rt,red,coef,2);assert not red(inv0(z)*z-1)
 R0=syl(C,P,red,coef,0);m,rr0=divmod(R0,U**12);assert not rr0 and m.degrees()==(0,0,0,0,0) and m
 print('true Legendre-column resultant at a marked root and actual fourth graph-pivot source',front,str(m),ra.degrees(),rt.degrees(),flush=True)
 print('true fifth-hole source zA,zT,Q5, F4, reduced q,L, true amplitude',front,[x.degrees()[:4] for x in (z0,z1,Q5,F,q,l,a,G)],flush=True)
 return (z0,z1,Q5,F,G),sub(P,0,Y),(A,B,ha,hb,H,C,P,q,l)
