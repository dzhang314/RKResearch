"""Exact second-receiver necessity with a true unmatched old horizon."""
import sympy as s
F=s.Rational
Y,l,t,b,x=s.symbols('Y ell t beta xi')
P=lambda z:z**2*(z-1)**2
basis=[Y**i-F(2,i+1)*Y for i in (2,3,4)]
ip=lambda f,z:s.integrate(f,(Y,0,z))
ev=lambda f,z:f.subs(Y,z)
I=lambda z:[ip(f,z)for f in basis]
O=[ev(f,l)-b*ev(f,1)for f in basis]
det=s.factor(s.Matrix([I(l),I(t),O]).det())
D=-l**2*t**2*(t-l)*(l-1)**2*(t-1)*(b*t-b-l**3+l*l*t)/60
assert s.factor(det-D)==0
beta=l*l*(t-l)/(1-t)
gam=(t-l)*P(t)/P(l)
om=(P(t)-gam*s.diff(P(l),l))/P(l)
assert all(s.factor(ip(f,t)-om*ip(f,l)-gam*o.subs(b,beta))==0
           for f,o in zip(basis,O,strict=True))
ratio=s.factor(om*(1-l)/(1-t))
sig=Y*(Y-1)*(Y-x)
assert s.factor(ip(sig,1)-(2*x-1)/12)==0
assert s.factor(ip(sig,l)-P(l)/4-(F(1,2)-x)*ip(Y*(Y-1),l))==0
A=ip(sig,l)-beta*ip(sig,1)
B=gam*ev(sig,l)-ip(sig,t)+ratio*ip(sig,l)
A0=s.fraction(s.factor(A))[0]
B0=s.fraction(s.factor(B))[0]
K=(l*l-4*l+1)*t+l*l+l
expected=-12*l**2*t**2*(t-l)**2*(l-1)*(t-1)*K
assert s.factor(s.resultant(A0,B0,x)-expected)==0
T=l*(l+1)/(4*l-l*l-1)
assert s.factor(A.subs(t,T)-l*l*(l-1)**2*(l-x)/(2*(2*l-1)))==0
assert s.factor((T-1)-((2*l-1)*(l-1)/(4*l-l*l-1)))==0
print('exact first-ker second-row determinant, recovered original tap and ratio on all three kernel inputs')
print('original cubic payment/resultant forces (ell²−4ell+1)t+ell²+ell=0')
print('guarded substitution forces xi=ell (actual second synthetic root)')
