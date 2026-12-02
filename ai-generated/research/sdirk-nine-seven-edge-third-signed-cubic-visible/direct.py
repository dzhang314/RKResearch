"""Independent physical 7+2 mass release in every orientation over the quadratic splitting extension."""
from pathlib import Path
from itertools import product
import importlib.util
from flint import fq_default_ctx as FC,fq_default_poly_ctx as QC
R=Path(__file__).resolve().parent.parent
sp=importlib.util.spec_from_file_location('physical_readings',R/'sdirk-nine-seven-edge-third-fifth-sink-match-excluded/direct.py');a=importlib.util.module_from_spec(sp);sp.loader.exec_module(a)
L=a.L;ev,fac,mul,sm,det=L.ev,L.fac,L.mul,L.elim,L.det
def run(n,qa,za,answer):
 K=FC(n,2,fq_type='FQ_NMOD');pol=QC(K);o,e=K(0),K(1);z=K(za);q=K(qa);I=7*q;m=2*I-6+z;pr=I**2-I*(6-z)+z*z-6*z+3
 def linear(zz):
  *_,D,Y,S,B=a.physical(n,qa,K,K(2),zz-K(2));return Y-m*D
 v0=linear(K(8));dv=linear(K(9))-v0;s=8-v0/dv
 count=0
 for x,y in ((I,s-I),(s-I,I)):
  M,H,r4,Fc,D,Y,Sold,B0=a.physical(n,qa,K,x,y);assert Y==D*m;S=[D*pr,-Y,D];P=mul([-3*q,e],M.L[3]);fs=[M.L[4],P];B=sm([[M.mu(3,g),M.mu(3,[o]+g)]for g in fs],[M.mu(2,mul(S,g))for g in fs])
  Bf=lambda h:6*D*ev(M.L[2],I-h)-(I-h-z)*ev(B,h);K2=sm([[e,K(t),K(t*t)]for t in (0,1,2)],[Bf(K(t))for t in (0,1,2)]);assert Bf(K(3))==ev(K2,K(3)) and Bf(I)!=o
  fourth=[v for v,j in pol(K2).roots()];fifth=[v for v,j in pol(S).roots()];assert len(fourth)==len(fifth)==2;assert set(map(str,H)).isdisjoint(set(map(str,fourth+fifth)))and set(map(str,fourth)).isdisjoint(set(map(str,fifth)))
  for r,t in (fourth,fourth[::-1]):
   hs,h3,F,W=a.m.seven(M,H,Fc,r,t,S[0],D,Y);w=[v/ev(S,h)for h,v in zip(hs,W)]
   m0=[M.mm[2][j]-sum(v*h**j for v,h in zip(w,hs))for j in (0,1,2)];m1=[M.mu(2,[o]*j+M.L[3])-sum(v*f*h**j for v,f,h in zip(w,F,hs))for j in (0,1)];Q=M.mu(2,mul(M.L[3],M.L[3]))-sum(v*f*f for v,f in zip(w,F))
   for y1,y2 in (fifth,fifth[::-1]):
    wg=(m0[1]-y2*m0[0])/(y1-y2);wh=m0[0]-wg;gg=(m1[1]-y2*m1[0])/(y1-y2);gh=m1[0]-gg
    assert m0[2]==wg*y1*y1+wh*y2*y2 and wg!=o and wh!=o
    mustzero=(y1-y2)**2*(wg*wh*Q-wh*gg*gg-wg*gh*gh);assert mustzero==K(answer)and mustzero!=o;count+=1
 print(n,count,'actual second/fourth/fifth orderings; independently fitted old and fourth indicator masses, recovered both live fifths and their cubic magnitudes; failed squared moment scaled to',answer)
if __name__=='__main__':run(233,85,189,69);run(65537,3669,46397,53314)
