"""Exact first-two-normal scalar/cardinal elimination for two vertical pairs."""
from sympy import symbols,Rational as Q,Poly,QQ,integrate,cancel,expand
t,u,v,y,P=symbols("t u v y P")
J=lambda a,w:integrate(a,(t,0,w))
C=t*(t-1)*(t-u)*(t-v)
assert expand(J(C,1)-((u+v)/12-u*v/6-Q(1,20)))==0
assert expand(J(cancel(C/(t-u)),1)-(2*v-1)/12)==0
assert expand(J(cancel(C/(t-v)),1)-(2*u-1)/12)==0
C=t*(t-1)*(t*t-P*t+P/2-Q(3,10))
assert J(C,1)==0
d5x=-J(t*C,1)
d5y=-J((t-y)*C,y)
Fu=J(t*(t-1)*(t-v)*(t-y),y)
eu=(u-y)*(2*v-1)*d5y-12*d5x*Fu
D=QQ.frac_field(P,y)
R=Poly(eu.subs(v,P-u),u,domain=D).rem(
    Poly(u*u-P*u+P/2-Q(3,10),u,domain=D))
a=-30*P*P+20*P*y+35*P-10*y-9
b=-3*P+2*y+2
assert cancel(R.nth(0)+y**3*(y-1)**3*a/300)==0
assert cancel(R.nth(1)-y**3*(y-1)**3*b/30)==0
assert expand(a.subs(P,(2*y+2)/3))==1
print("Exact pure P4 first-normal geometry and both literal D5/pair-tap identities: their common reduced constants give 1=0.")
