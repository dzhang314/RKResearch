"""Original two quartic reads at the early clock-one Euler mate."""
from sympy import QQ, factor, resultant
from sympy.polys.fields import field

F,s,t,d=field('s t d',QQ)
o=F(1)
B=(d/s+o/2)/(s-1);A=-o/2-B
alpha=s*s/2+d
E=lambda y:2*d/3+(alpha-s**3/3-2*d/3)*(y-1)/(s-1)
f=lambda y:-alpha*(y-1)/(2*(s-1))
gamma=(f(t)-A*d-B*E(t))/(A*t*t/2+B*t**3/3)
c=(d/gamma-A*t-B*t*t)/(t*(t-1)*(t-s))
a=A+c*s;b=B-c*(s+1)
beta=b/c+1+s+t
G=-(a/(2*c)+b/(3*c)+o/4)
L=(c*s*t-beta*a)/2+(a-c*(s+t+s*t)-beta*b)/3
ss,tt,dd=[v.as_expr()for v in (s,t,d)]
P=G.numer.as_expr();Q=L.numer.as_expr()
assert factor(resultant(P,Q,tt)+3*dd*(2*dd+ss**2)**2*(ss-1)*
              (2*dd+2*ss**2-ss)*(2*dd+3*ss**2-2*ss))==0
d1=ss*(1-2*ss)/2;d2=ss*(2-3*ss)/2
assert factor(G.as_expr().subs(dd,d1)-(4*ss-1)*(tt-1)/12)==0
assert factor(L.as_expr().subs(dd,d1)+(2*ss-1)*(tt-1)/6)==0
assert factor(G.as_expr().subs(dd,d2)+(2*ss-1)/12)==0
assert factor(L.as_expr().subs(dd,d2)-(3*ss-2)/12)==0
print('The exact t-resultant leaves two guarded delta branches; original quartic probe pairs never both vanish')
