"""Direct physical fourth/fifth graph calibration for arbitrary distinct first four nonfirst labels."""
import importlib.util
from pathlib import Path
sp=importlib.util.spec_from_file_location('ordinary_literal',Path(__file__).resolve().parent.parent/'sdirk-eight-undetected-five-active-silent-fifth-eighth/direct.py');L=importlib.util.module_from_spec(sp);sp.loader.exec_module(L)
def early(F,W,v,fr,g,A,B,s,y):
 X=W.gen();m=F(0) if fr=='star' else F(1+6*v)/2;ha,hb=(A-1)/2,(B-1-m)/2;nd=[A,B,s];E=(s-A)*(s-B);E3=(y-A)*(y-B)*(y-s)
 if E.is_zero() or E3.is_zero():return None
 def rr(h):
  a,b,c=L.ord3(s,h);return c-(A+B)*b+A*B*a
 h4=-rr(F(0))/(rr(F(1))-rr(F(0)));hs=[ha,hb,h4];leg=lambda e:L.leg(g*e)[0];l=L.ips(X,[A,B],[leg(A)/ha,leg(B)/hb]);la=L.ips(X,[A,B],[F(1),(hb+m*ha)/hb]);lt=L.ips(X,[A,B],[(A**3-A**4/4+2*ha)/ha,(B**3-B**4/4+2*hb+m*A**3)/hb]);d=(leg(s)-l(s)*h4)/E
 if d.is_zero():return None
 a,t=L.literal(F,X,[A,B],[ha,hb],s,h4);ra=(a-la(s)*h4)/E;rt=(t-lt(s)*h4)/E
 def row(h):
  a,t=L.literal(F,X,nd,hs,y,h);return d*(a-la(y)*h)-ra*(leg(y)-l(y)*h),d*(t-lt(y)*h)-rt*(leg(y)-l(y)*h)
 a0,t0=row(F(0));ea,et=row(F(1));ea-=a0;et-=t0;q=(a0*et-t0*ea)/(d*E3)
 if q.is_zero():
  if ea.is_zero() and et.is_zero():return q,hs,None
  hh=-a0/ea if not ea.is_zero() else -t0/et;assert all(z.is_zero() for z in row(hh));return q,hs,hh
 return q,hs,None
def integral(F,fun):
 w=[41,216,27,272,27,216,41];return sum((k*fun(F(i)/6) for i,k in enumerate(w)),F(0))/840
