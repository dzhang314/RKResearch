"""Fraction-free symmetric profile and first true terminal equation, retaining units on the nonzero-head-response chart."""
import sys
from pathlib import Path
sys.dont_write_bytecode=True
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'sdirk-eight-coprime-mixed-quartic-alternate-star-real-rank-four'))
from shape import *
@lru_cache(None)
def law():
 x=g-4;n=rv(x**4+30*x*x-40*x+105);d=rv(8*x**4+20*x**3+180*x*x+100*x+220);assert n.gcd(d).degrees()==(0,0,0,0,0);return n,d
def node(n):
 n0,d=law();assert n==n0;return rv((y*y-4*y+2)*(n*y*y-d*y+n*s))
@lru_cache(None)
def regular():
 n,d=law();t0,t1,t2,a,b=main();A,B,H,C,L,Y,E,D,*_=head();H=ev(H,1,y);hA,hB=ev(H,0,A),ev(H,0,B);ell=rv(((B-y)*ev(L,0,A)*inv(hA)+(y-A)*ev(L,0,B)*inv(hB))*inv(B-A));D=div(rv(L-ell*H),E);DL=rv(op(D,0,0)-s*op(D,0,2));assert not rv(n*op(D,0,1)+d*op(D,0,2))
 T=rv(t0+t1*y+t2*y*y);S=rv(a*C+b*L);K=node(n);M=div(rv(H*T-S),K);assert M.degrees()[0]==1
 P=rv(n*(6*n+s*(d-9*n)));Q=rv((s-18)*n*n+9*d*n-d*d);N=rv(n*P*P+d*P*Q+n*s*Q*Q);T0=rv(n*(t0-s*t2));T1=rv(n*t1+d*t2);aa=rv(8*n*(T0*(n*P+Q*d)+n*T1*Q*s));bb=rv(8*n*n*(T1*P-T0*Q));k=rv(aa+bb*y);pair=rv(n*y*y-d*y+n*s);div(rv(H*k-N*T),pair)
 pp=rv(-N*ell*T-DL*E*k);W=div(rv(N*T*T*L+S*pp),K);ww=W
 wfs=[]
 for name,mask in [('n',n),('N_H',N),('D_L',DL),('A',a),('B',b),('lcT',t2),('resST',S.resultant(T,0))]:
  h=ww.gcd(mask)
  while sum(h.degrees())>0:ww=div(ww,h);wfs.append((name,h.degrees()[1:3]));h=ww.gcd(mask)
 print('original regular symmetric S,T,M,SH4norm,W,proper W',[(z.degrees()[:3]) for z in (S,T,M,N,W,ww)],'paid scalar costs',wfs,flush=True)
 wt=ev(ww,0,g);print('actual ordinary-terminal plane W(t) factors',[(z.degrees()[1:3],k,str(z)[:70]) for z,k in wt.factor()[1]],flush=True);return S,T,M,ww,wt,(n,d,N,DL,a,b,t2)
if __name__=='__main__':regular()
