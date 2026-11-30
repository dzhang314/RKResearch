"""True noncubic star fourth/fifth interpolation, using P(y), not an unproved Legendre-pivot ratio."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'sdirk-eight-mixed-quintic-star-cubic-entire-weight-independent-eighth'))
from paid import *
@lru_cache(None)
def noncubic():
 s=p;y=(3*s-1)/2;U=t+1;L=X**4-2*U*X**3+Q(9,7)*U**2*X**2-Q(2,7)*U**3*X+U**4/70;C=X**3-Q(3,2)*U*X**2+Q(3,5)*U**2*X-U**3/20;e=X*X-4*X+2;H=(6-18*X+9*X*X-X**3)/8;l=2*(X-3)*L%e;lC=2*(X-3)*C%e;D=div(L-H*l,e);w=div(C-H*lC,e);ds=at(D,s);ls=at(l,s);ly=at(l,y);lsC=at(lC,s);lyC=at(lC,y);Hs,Hy=at(H,s),at(H,y);ws,wy=at(w,s),at(w,y);d2=co(D,4,2);d1=co(D,4,1);V=d2*(s+y)+d1;Ef=Q(4,3)*ds*(5-s)+ly;hF=Ef*Hy+V*at(e,y)*(y-s)
 Dy=rd(Ef*at(D,y)-ly*V*(y-s));wyf=rd(Ef*wy-lyC*V*(y-s));assert Dy==ds*(Q(4,3)*(5-s)*at(D,y)+ly);nf=rd(r*Dy+wyf);A=rd((y-X)*(Hs*nf-hF*ws)+(X-s)*r*hF*ds);nu=rd((y-s)*ds*nf);sc=rd((y-s)*ds*hF)
 S=rd(A*L+sc*C);T=rd(A*l+sc*lC+nu*e);assert at(S,s)==Hs*at(T,s) and Ef*at(S,y)==hF*at(T,y)
 N4=e*(X-s)*(X-y);Hq=Ef*H+V*e*(X-s);assert not (rd(Ef*S-Hq*T)%N4)
 # Direct signed cubic cofactor. Quotient all four head roots in the original ring.
 jr=(y-s)*Hs*hF;J=rd(jr*T*l+e*((y-X)*ds*at(T,s)*hF+(X-s)*Dy*at(T,y)*Hs));assert rd(at(J,s)*Hs)==rd(jr*at(T,s)*at(L,s))
 K4=div(rd(jr*T*T*L-S*J),N4)
 # Independent true sixth predecessor necessity for arbitrary cubic on the four physical heads.
 ap=[co(Hq,4,j) for j in range(4)];M=rd(L*T-l*S);A0=rd(ap[0]*(X-1)+ap[1]*(X*X/2-X)+ap[2]*(X**3/3-X*X)+ap[3]*(X**4/4-X**3));A1=rd(-2*ap[0]-2*ap[1]-Q(4,3)*ap[2]+ap[3]*(2*X-2));h6=rd((Ef-ap[3])*M-4*ds*(A0*T+A1*S));q,rem=divmod(h6,N4);print('actual sixth raw remainder after four true cuts:',rem.degrees(),len(rem.to_dict()),flush=True);assert not rem;assert q.degrees()[4]<=2
 c=t-u;k=1+2*u-u*u;gstar=rd(2*at(S,c)*at(T,t)-k*at(S,t)*at(T,c));guards=[('U',U),('E(s)',at(e,s)),('E(y)',at(e,y)),('s-y',s-y),('Hs',Hs),('hF',hF),('ds',ds),('Ef',Ef),('V',V),('Et',at(e,t)),('Ec',at(e,c)),('s-t',s-t),('y-t',y-t),('s-c',s-c),('y-c',y-c)]
 def pp(z):
  out,ee=pay(z,guards);print('actual noncubic source original/paid',z.degrees(),ee,out.degrees(),len(out.to_dict()),flush=True);return out
 G,K,Qi=pp(gstar),pp(K4),pp(q);N1,N2=pp(at(K,t)),pp(at(K,c));x0,rt=lin(K,t);m0,rc=lin(x0,c);assert rt==at(K,t);R6=rd((co(m0,4,2)*co(Qi,4,0)-co(m0,4,0)*co(Qi,4,2))**2-(co(m0,4,2)*co(Qi,4,1)-co(m0,4,1)*co(Qi,4,2))*(co(m0,4,1)*co(Qi,4,0)-co(m0,4,0)*co(Qi,4,1)))
 return [G,N1,N2,R6],guards,(S,T,Hq,Ef,ds,hF,N4,Qi)
