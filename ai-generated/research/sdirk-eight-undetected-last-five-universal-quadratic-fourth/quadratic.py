"""Universal true scalar w moment on the cubics masked by the two nonterminal ordinary clocks."""
from pathlib import Path
import sys,itertools
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'sdirk-eight-undetected-last-five-at-most-one-silent-ordinary-match'))
from surface import *
@lru_cache(None)
def lam(re):
 H,U,(D,n1,n0),ts,_=raw('star',re);g,w=gg,rr;k9=rd(g*g+2*g*w-w*w)
 if re=='star':ks=[k9,k9,g*g]
 else:
  K=rd(-2*g**3+g*g*w+4*g*w*w-w**3);ks=[rd((g*g+4*g*w-4*w*w)*K+4*g*g*w*w*(3*w-2*g)),rd(k9*K),rd(g*g*K)]
 Ws=[];I=lambda q:rd(sum(cz(q,5,j)/(j+1) for j in range(1+q.degrees()[5])))
 for i in range(3):
  j,k=[v for v in range(3) if v!=i];bs=I(rd((yy-ts[j])*(yy-ts[k])*U));Ws.append(rd((-1)**i*(ts[k]-ts[j])*ks[i]*bs))
 common=Ws[0].gcd(Ws[1]).gcd(Ws[2]);Ws=[divq(f,common) for f in Ws];mom=[rd(sum(ws*z**j for ws,z in zip(Ws,ts))) for j in range(4)];return H,U,(D,n1,n0),ts,mom,Ws
@lru_cache(None)
def quadratic(fr,re):
 K,U,guard,ts,M,weights=lam(re);ef,early,F0,F1,P=six(fr);A,B,m,ha,hb,H,d,ra,rt=early;G,W,S=gg,rr,ss;a,b,z=rd(G*A),rd(G*B),rd(G*S);u=Az(U,5,z);ax,bx=[rd(Az(U,5,c)*invc(h)) for c,h in ((a,ha),(b,hb))];P0=lambda e,t:rd(M[2]-(e+t)*M[1]+e*t*M[0]);P1=lambda e,t:rd(M[3]-(e+t)*M[2]+e*t*M[1]);L0,L1=P0(a,b),P1(a,b);pb,qb,pa,qa=P0(b,z),P1(b,z),P0(a,z),P1(a,z)
 B0=rd(bx*qb-ax*qa);B1=rd(G*(ax*pa-bx*pb));df=rd(pb*qa-pa*qb)
 C=rd(u*df+H*(L0*B0+L1*(ax*pa-bx*pb)))
 # Row determinant for [qb,-pb,ax],[qa,-pa,bx],[H L1,-H L0,u]: u*(pb*qa-pa*qb)+H*(L0*(bx*qb-ax*qa)+L1*(ax*pa-bx*pb)).
 assert not Az(C,4,A) and not Az(C,4,B);q=divide(C,rd((S-A)*(S-B)));pp=q;cs=[cz(q,4,j) for j in range(3)];assert q.degrees()[4]==2
 exp=rd(G*(gg*gg+2*gg*rr-rr*rr)*rr**2*(gg-rr)**2*(2*gg-rr)**2) if re=='star' else rd(G*(gg*gg+2*gg*rr-rr*rr)*(2*gg**3-gg*gg*rr-4*gg*rr*rr+rr**3)*rr**4)
 # Divide only the physical diagonal, terminal gaps, ninth nonzero factor and arithmetic third-tap pole; keep head-field units unnormalized.
 cq=divide(q,exp);assert rd(cq*exp)==q and cq.degrees()[4]==2
 print('original degree-two all-match fourth, before and after explicit paid constant-in-s factors',fr,re,q.degrees()[2:5],cq.degrees()[2:5],flush=True)
 return cq,B0,B1,U,ts,K,guard,(L0,L1,df,ax,bx,pb,qb,pa,qa),exp
