"""Original three projections; no output-weight equality, proper calibration factors before finite reduction."""
from pathlib import Path
import sys,itertools
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'sdirk-eight-undetected-last-five-universal-quadratic-fourth'))
from quadratic import *
from flint import fmpq_poly,fmpz_poly
@lru_cache(None)
def pieces(fr,re):
 q,B0,B1,U,ts,K,gu,mat,exp=quadratic(fr,re);L0,L1,df,ax,bx,pb,qb,pa,qa=mat;ef,early,F0,F1,P=six(fr);A,B,m,ha,hb,H,*_=early;g=gg;gy=g*yy;gs=g*ss;us=Az(U,5,gs);uy=Az(U,5,gy);hy=Az(H,4,yy);ref=rd(L1-gs*L0)
 # Unnormalized source y is the same true fifth coordinate for the three rows, not an eliminated filler.
 R0=divide(rd(uy*(qb-gy*pb)-ax*hy*ref),rd(yy-A));R1=rd(-ax*ref*(yy-B)*(yy-ss));ea,et,pa0,pt=ef;cor=rd(ea*R0-pa0*R1);C0=divide(rd(us*qb-ax*H*L1),rd(ss-A));C1=divide(rd(g*(ax*H*L0-us*pb)),rd(ss-A));gap=rd(rr*(g-rr)*(2*g-rr)) if re=='star' else rr**2
 B0,B1,C0,C1=[divide(k,gap) for k in (B0,B1,C0,C1)]
 # V-units and rational scalars are deliberately retained, rather than relying on multivariate gcd normalization.
 assert (q.degrees()[4],B0.degrees()[4],B1.degrees()[4],C0.degrees()[4],C1.degrees()[4])==(2,1,1,2,2)
 Q5=geometry(fr)[0][4];assert Q5.degrees()[4:]==(2,2) and cor.degrees()[4:]==(4,3)
 return q,B0,B1,C0,C1,Q5,cor,K
def coeff(P,idx,j):
 return P.context().from_dict({tuple(0 if i==idx else z for i,z in enumerate(e)):a for e,a in P.to_dict().items() if e[idx]==j})
def mred(A,i,h):
 n=h.degrees()[i];x=h.context().gens()[i];assert coeff(h,i,n)==1
 while A and A.degrees()[i]>=n:
  d=A.degrees()[i];A-=coeff(A,i,d)*x**(d-n)*h
 return A
def mp4(a,p,v):
 C=nmod_mpoly_ctx.get(('T','w','s','y'),p);out={}
 for (i,u,g,w,s,y),co in a.to_dict().items():
  assert u==0;e=g,w,s,y;out[e]=(out.get(e,0)+int(co.p)*pow(int(co.q),-1,p)*v**i)%p
 return C.from_dict(out)
def un4(m,i=0):
 dic=m.to_dict();p=m.context().modulus();assert all(not any(x for j,x in enumerate(e) if j!=i) for e in dic)
 return nmod_poly([int(dic.get(tuple(k if j==i else 0 for j in range(4)),0)) for k in range(1+m.degrees()[i])],p)
def scalar(X):return fmpq_poly([i for i in X])
def raw_hom(fr,re,p,v,shift):
 q,B0,B1,C0,C1,Q5,cor,H=pieces(fr,re);g=gg-shift*rr;tr0=lambda f:mp4(Az(f,2,g),p,v);h=tr0(H);h=h*pow(int(coeff(h,1,9).leading_coefficient()),-1,p);red=lambda m:mred(m,1,h);tr=lambda m:red(tr0(m));q,b0,b1,c0,c1=map(tr,(q,B0,B1,C0,C1));out=[]
 for pol,lo,li,dy,ds in ((Q5,b0,b1,2,4),(cor,b0,b1,3,7),(Q5,c0,c1,2,6)):
  terms=[tr(cz(pol,5,j)) for j in range(dy+1)];v0=red(sum(red(t*red((-lo)**j)*red(li**(dy-j))) for j,t in enumerate(terms)));assert v0.degrees()[2]==ds and q.degrees()[2]==2
  D=red(q.resultant(v0,2));F=un4(h.resultant(D,1));out.append((F,D))
 return h,out
