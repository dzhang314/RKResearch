"""Four actual arithmetic head pegs, exact missing quartic, and two named original boundary polynomials."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'sdirk-eight-coprime-mixed-quartic-arithmetic-rank-weight-independent-eighth'))
from rk8_rank_compact import *
from sympy import sqrt_mod
def ex0(z,a):
 ac=sub(a,4,-v0);n=red(a*ac);q,r=divmod(red(z*ac),n);assert not r and not red(q*a-z);return q
def scontent(a):
 K=NF(Qq([-2,0,1]));ds=a.to_dict();m,n=a.degrees()[2:4]
 z=[[Qq([ds.get((0,0,i,j,k),0) for k in range(2)]) for i in range(m+1)] for j in range(n+1)];h=z[0]
 for w in z[1:]:h=K.gcd(h,w)
 return cc.from_dict({(0,0,i,0,k):w for i,p in enumerate(K.mon(h)) for k,w in enumerate(p.coeffs()) if w})
@lru_cache(None)
def actual():
 Q,fc,fl,hn,hs,jg,D,A,B,C,L,tc,tl=geometry0();at=lambda z,k:sub(z,0,k);E=red((X-A)*(X-B)*(X-s0));E4=red(E*(X-Y));ds=lambda z:lin(lin(z,2,A),2,B)
 fc,fl,tc,tl=map(ds,(fc,fl,tc,tl));S=red(fl*C-fc*L);T=ex0(red(fl*tc-fc*tl),hs);psi=red(hn*tl+fl*E);Z=red(C*tl-L*tc)
 for n in (A,B,s0):Z=lin(Z,0,n)
 P=lin(red(hn*Z+S),0,Y);b=coef(S,0,4);assert coef(P,0,3)==b and b==-fc;assert not red(fl*E4*P-(S*psi-hs*hn*T*L))
 prod=red(T*psi);aa=coef(prod,0,5);J=red(aa*X+coef(prod,0,4)-aa*coef(E4,0,3));assert red(prod-E4*J).degrees()[0]<=3
 W=red(J*S-fl*T*P);d=at(W,t0);assert W.degrees()[:4]==(4,9,15,16)
 c=scontent(syl(Q,hn,red,coef,1));gh=coef(fl,1,3);g=ex0(gh,scontent(gh));assert c.degrees()[2:4]==(3,0) and g.degrees()[2:4]==(2,4)
 print('actual four-predecessor regular head and honest cubic, graph boundaries', [(w.degrees()[:4]) for w in (Q,S,T,W,c,g)],flush=True)
 return Q,S,T,W,d,c,g,fl,fc,hn,hs,jg,A,B
@lru_cache(None)
def graph():
 Q,S,T,W,d,c,g,fl,fc,hn,hs,jg,A,B=actual();qo=[coef(Q,1,i) for i in range(3)];fo=[coef(fl,1,i) for i in range(4)];ex0(fo[3],g)
 for i,j in ((0,1),(0,2),(1,2)):ex0(red(qo[i]*fo[j]-qo[j]*fo[i]),g)
 prof=[qnum(norm(syl(g,z,red,coef,3))).numer() for z in qo];h=prof[0].gcd(prof[1]).gcd(prof[2]);assert [z.degree() for z in prof]==[32,32,24] and h.degree()==0
 rows=[qnum(norm(syl(qo[i],qo[j],red,coef,3))).numer() for i,j in ((0,1),(0,2),(1,2))];h=rows[0].gcd(rows[1]).gcd(rows[2]);print('global Q identically zero finite fourth profile without graph premise',[q.degree() for q in rows],h.degree(),[(str(z)[:100],m) for z,m in h.factor()[1]],flush=True)
 assert [z.degree() for z in rows]==[32,24,16] and h.degree()==0
 return rows,h
if __name__=='__main__':actual();graph()
