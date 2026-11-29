"""Original arithmetic rear ratios on the coprime gap front, for early ordinary silence."""
from pathlib import Path
import os,sys
sys.dont_write_bytecode=True
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'sdirk-eight-quadratic-coprime-mixed-quartic-star-gap-arithmetic-middle'))
from arithmetic import *
@lru_cache(None)
def early_arith():
 A,B,H,C,L,Y,E,D,e,z,TC,TL,FC,FL,S,T,bs=head();W,N=middle();u=y;k=1+2*u-u*u;ts=ev(T,0,g);d=g-2*u;w=ev(W,0,g)
 r=rv(-2+u+4*u*u-u**3);j=rv(2+3*u-12*u*u+4*u**3);assert not rv(r*ev(k,0,2*u)+k*j+4*u*u*(3*u-2))
 G=div(rv(ev(W,0,g-u)*ts-k*w*ev(T,0,g-u)),u);f=div(G,D);R=div(rv(r*div(rv(ev(G,0,2*u)-G),u)-2*(3*u-2)*w*ev(T,0,d)),D);qAr=geom()[-1]
 guards=[('D',D),('St',ev(S,0,g)),('Tt',ev(T,0,g)),('Wt',w),('lcT',op(T,0,2)),('B0',bs[0]),('B1',bs[1]),('z',z),('e',e),('FC',FC),('gcdST',S.resultant(T,0)),('gamma',g+1),('tAB',ev(E,0,g)),('ts',g-s),('tY',g-Y),('sY',s-Y),('YAB',ev(E,0,Y))]
 def strip(t):
  paid=[]
  for label,gg in guards:
   c=t.gcd(gg)
   while sum(c.degrees())>0:
    t=div(t,c);paid.append((label,c.degrees()[1:3]));c=t.gcd(gg)
  return scalar(t),paid
 print('genuine universal arithmetic ratio three parents',[(q.degrees()[:3]) for q in (f,R,qAr)],flush=True);return f,R,qAr,strip
@lru_cache(None)
def pair(ix):
 f,R,B2,strip=early_arith();U=(R,B2)[ix];rr=rv(f.resultant(U,0));print('full arithmetic ratio pair',ix,rr.degrees(),len(rr),flush=True);out,co=strip(rr);print('proper arithmetic ratio pair',ix,out.degrees(),len(out),co,flush=True);return out
if __name__=='__main__':pair(int(os.environ.get('RK8_PAIR','0')))
