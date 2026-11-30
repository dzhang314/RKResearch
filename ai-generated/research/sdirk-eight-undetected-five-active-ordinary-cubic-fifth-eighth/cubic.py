"""Physical ordinary fifth with h₅=H(y)=0. The earlier silent fourth is recovered by its genuine fifth compatibility."""
import sys
from pathlib import Path
R=Path(__file__).resolve().parent.parent
sys.path.insert(0,str(R/'sdirk-eight-undetected-five-active-ordinary-fourth-sixth-eighth'))
from fibers import *
from receipt import PLACES,CONTROL
def frame(E,Y,g,fr,v,y):
 x=Y.gen();o=E(0);one=E(1);a,b=E(2+2*v),E(2-2*v if fr=='star' else 3+4*v);m=o if fr=='star' else E(1+6*v)/2;ha,hb=(a-1)/2,(b-1-m)/2;L4=L.leg(g*x)[0];l=L.ips(x,[a,b],[L4(a)/ha,L4(b)/hb]);la=L.ips(x,[a,b],[one,(hb+m*ha)/hb]);lt=L.ips(x,[a,b],[(a**3-a**4/4+2*ha)/ha,(b**3-b**4/4+2*hb+m*a**3)/hb])
 def rr(x,h):
  p,q,r=L.ord3(x,h);return r-(a+b)*q+a*b*p
 H=-rr(x,o)/(rr(o,one)-rr(o,o));e=(x-a)*(x-b);d,r=divmod(L4-l*H,e);assert r.is_zero() and H(y).is_zero()
 if fr=='star':
  assert d.degree()==2;s=-y-d[1]/d[2];assert (d(s)-d(y)).is_zero()
 else:s=6+4*E(v)-y
 assert all(not (s-e).is_zero() for e in (a,b,y)) and all(not (y-e).is_zero() for e in (a,b))
 gaps=L.prod(E(1),[nd1-nd0 for nd1,nd0 in itertools.combinations((a,b,s,y),2)]);assert not gaps.is_zero();gaps*=ha*hb*L4(y);gaps*=d[2] if fr=='star' else E(1);h=H(s);Lh=L4(s)-l(s)*h;assert not Lh.is_zero();AA,TT=L.literal(E,x,[a,b],[ha,hb],s,h);alA=(AA-la(s)*h)/Lh;alT=(TT-lt(s)*h)/Lh
 nd=[a,b,s,y];hs=[ha,hb,h,o];A5,T5=L.literal(E,x,nd[:3],hs[:3],y,o);guard5=[A5-alA*L4(y),T5-alT*L4(y)];vv=[e for e in guard5 if not e.is_zero()]
 w=gaps*Lh;assert not w.is_zero()
 if vv:return w*vv[0],'fifth',(nd,hs,alA,alT)
 assert not h.is_zero();return w*h,'keep',(nd,hs,alA,alT)
def run(fr,re,p,v,y0,early=None,wts=None,comparison=None,independent=None):
 from grade5 import grade5
 V,H,K=orig(fr,re);hh=val3(H,p,v,y0);KP=redty(K,p,v,y0);base=fq_default_ctx(p,1);W0=fq_default_poly_ctx(base);cnt=Counter();records=[]
 assert monic4fr(p,v,fr)(y0)==0 and hh.degree()==(15 if re=='star' else 30) and hh.gcd(hh.derivative())==1
 if comparison is not None:assert comparison(fr,re,p,v,y0)==hh/hh.leading_coefficient()
 for ft,e in factors(hh):
  E,Y,ip,t=extend(base,W0,W0(list(map(int,ft.coeffs()))));x=Y.gen();assert e==1;g=1/(1+t);y=E(y0);k=evv(KP,E,Y,t);a=k[3];assert k.degree()==3 and not k(y).is_zero() and not k(t).is_zero() and k.gcd(k.derivative()).degree()==0
  q=k(t-x);U=q.gcd(k(t-2+x) if re=='star' else k(t-2*x));assert U.degree()==(2 if re=='star' else 1) and U.gcd(U.derivative()).degree()==0
  capture,tag,head=frame(E,Y,g,fr,v,y);assert tag==('keep' if fr=='star' else 'fifth') and not capture.is_zero();nd,hs,alA,alT=head
  if early is not None:early(E,Y,g,fr,v,y,nd,hs,tag)
  weight=int(((1+t)*a*k(y)*k(t)*capture).norm())%p
  for fu,eu in factors(U):
   F,W,jp,u=extend(E,Y,fu);t0=jp(t);d=2-u if re=='star' else 2*u;z=-jp(k[2]/a)-(t0-u)-(t0-d);kk=1+2*u-u*u;assert eu==1
   pe=[jp(y),t0,t0-u,t0-d,z];gap=L.prod(F(1),[m-n for m,n in itertools.combinations(pe,2)]);assert not gap.is_zero() and not kk.is_zero() and L.cast(W,k,jp)(z).is_zero();baseguard=kk*gap
   if wts is not None:wts(F,W,fr,re,p,v,jp(g),pe)
   if tag=='keep':
    nd0=list(map(jp,nd));hs0=list(map(jp,hs));alA0,alT0=jp(alA),jp(alT);ms=L.ord3(z,F(0));L4=L.leg(jp(g)*z)[0];mat=[[e**i for e in nd0]+[ms[i]] for i in range(3)]+[hs0+[alA0*L4],[e**3 for e in nd0]+[z**4/4-z**3+alT0*L4]];de=L.det(F,mat);assert not de.is_zero();se=grade5(F,W,fr,p,v,jp(g),nd0,hs0,z,alA0,alT0,control=independent);assert not se.is_zero();baseguard*=de*se
   weight=weight*int(baseguard.norm())%p;cnt[tag]+=ft.degree()*fu.degree()
  assert weight;records.append((ft,weight))
 assert sum(cnt.values())==30;print('true cubic fifth + free reverse gap; full nonzero fifth or sixth and seventh',fr,re,p,v,y0,dict(cnt),flush=True);return hh/hh.leading_coefficient(),records
