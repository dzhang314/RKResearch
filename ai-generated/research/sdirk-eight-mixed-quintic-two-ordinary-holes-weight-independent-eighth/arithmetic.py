"""Original nonhole fifth and terminal amplitude fit, paid quadratic recurrence; no reverse weight ratio."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'sdirk-eight-silent-eighth-two-holes-arithmetic'))
from check_arithmetic import geometry,rd,Az,cz,Q,gg,ss,yy,rr,uu,formal_div,degree,modpoly,unip
from functools import lru_cache
from flint import nmod_mpoly_ctx,nmod_poly,fmpz,fmpq_poly
@lru_cache(None)
def orig():
 (ea,et,pa,pt,q5,j,cc),(a,b,m,ha,hb,h4,d,ra,rt,ellY,a1,b1)=geometry('arithmetic');x=1-gg;c=x-gg*uu;k=rd(1+2*uu-uu*uu)
 E=lambda z:rd((z-gg*a)*(z-gg*b)*(z-gg*ss));H=lambda z:rd(sum(cz(h4,4,i)*gg**(3-i)*z**i for i in range(4)));A=rd(2*E(c)-k*E(x));B=rd(2*H(c)-k*H(x));h=formal_div(rd(A*H(rr)-B*E(rr)),gg)
 def hank(h):
  a,b,c,d,e=[rd(sum(cz(h,3,i)/Q(1+j+i) for i in range(4))) for j in range(5)];return rd(a*(c*e-d*d)-b*(b*e-c*d)+c*(b*d-c*c))
 K=hank(h);L,F,T=[rd(x*B-y*A) for x,y in ((j,cc),(ea,pa),(et,pt))]
 # At every physical sigma, A sigma+B=E_A sigma+P_A=J sigma+cc=0; no division by a potentially zero linear factor.
 Pg=rd(q5.resultant(L,5));print('arithmetic true original grades K,A,B,Q,L,Pg,three fifth rows',*[degree(v) for v in (K,A,B,q5,L,Pg,F,T)],flush=True)
 results=[rd(q5.resultant(z,5)) for z in (F,T)];base=rd(Pg.resultant(K,4));assert degree(base)==(120,0,0) and min(z[2] for z in base.to_dict())==3;root=formal_div(base,gg**3)
 print('original arithmetic height grade 120 and exact gamma valuation 3; added true fourth grades',[degree(z) for z in results],flush=True)
 return (K,A,B,q5,L,Pg,F,T,ea,et,pa,pt,j,cc,*results,base,root)

def md(f,p,t,u):
 C=nmod_mpoly_ctx.get(('g','s','y'),p);co={}
 for (i,j,g,r,s,y),a in f.to_dict().items():assert not r;co[g,s,y]=(co.get((g,s,y),0)+int(a.p)*pow(int(a.q),-1,p)*pow(t,i,p)*pow(u,j,p))%p
 return C.from_dict(co)
