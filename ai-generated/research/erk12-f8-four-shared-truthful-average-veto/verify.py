"""Exact pure-cubic and original r-tap compatibility for the truthful p average."""
from pathlib import Path
from hashlib import sha256
import os
import sympy as S
root=Path(os.getenv('RK_RESEARCH_DIR',str(Path(__file__).resolve().parent.parent)))
src=root/'erk12-twenty-f8-dense-five-zero-rank'/'verify.py'
assert sha256(src.read_bytes()).hexdigest()=='5cab9100010a2b578f1fb129e992ea6cdd36aebd40fefd630aa58b562a730f5d'
Y,t,r,v,B=S.symbols('Y t r rho old_rt')
P=Y*(Y-1)*(Y-t)*(Y-r)
Q=S.Rational
eq=lambda f,g=0:S.cancel(f-g)==0
I=lambda f,x:S.cancel(sum(c*x**(j+1)/(j+1)for (j,),c in S.Poly(f,Y).terms()))
assert I(Y*(Y-1),1)==-Q(1,6)
b0=t*t*(3-2*t);b1=t*t*(t-1)
assert eq(b0/2+b1,t*t/2) and eq(b0/3+b1,t**3/3)
mt=-t*t*(t-1)**2/4
assert eq(b0/4+b1-t**4/4,mt)
print('actual true quartic p and zero t-Cd payment give nonzero pure t cubic mode')
b=(1-r)/(t-r);c=(t-1)/(v*(t-r))
assert eq(b+c*v,1) and eq(b*(1-t)+c*v*(1-r))
a=b*t*t*(2*t-3)+c*r*r*(2*r-3)-6*c*t*(t-1)*B
f=S.cancel(P/(Y-t))/S.diff(P,Y).subs(Y,t)+v*S.cancel(P/(Y-r))/S.diff(P,Y).subs(Y,r)
assert eq(f.subs(Y,0)) and eq(f.subs(Y,1)) and eq(f.subs(Y,t),1) and eq(f.subs(Y,r),v)
A=lambda q:S.cancel(a*I(q,1)+b*I(q,t)+c*I(q,r)+mt*S.Poly(q,Y).nth(3))
K=r*r*(r-1)**2-v*t*t*(t-1)**2
orig=4*t*(t-1)*(t-Q(1,2))*B-K
eq_f= A(f)
num,den=eq_f.as_numer_denom()
assert eq(S.resultant(num,orig,B),4*r*t*(r-1)*(r-t)*(t-1)*K)
# Only t=1/2 loses the honest predecessor pivot; keep it.
v0=r*r*(r-1)**2/(t*t*(t-1)**2)
assert eq(eq_f.subs(v,v0).subs(t,Q(1,2)),
          B/(16*r*r*(r-1)**2*(2*r-1)))
assert eq(A(P).subs({v:v0,B:0}),3*t*t*(t-1)**2/5)
print('original r alias and high f force K=0; at singular t=1/2, high f still forces actual r<-t tap zero')
print('actual leading quartic equation is then 3*t^2*(t-1)^2/5, nonzero for every live distinct t')
