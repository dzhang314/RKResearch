"""Exact shifted paired scalar algebra at d=1/2."""
import sympy as s
F=s.Rational
X=s.symbols('X');W=X*(1-X)
ip=lambda f:s.integrate(f,(X,0,1))
g2=X**2-X+F(1,5)
assert ip(W*g2)==ip(W*X*g2)==0
assert s.discriminant(3*X**2-15*X+20,X)==-15
q=(66*X**4-132*X**3+84*X**2-18*X+1)/66
assert 2*ip(W*q)==F(4,3465)
S0,c=s.symbols('S0 c')
d=F(1,2);ss=1-d
assert s.expand((S0*(1-ss))/d-S0)==0
assert s.expand((c*S0*ss-c*S0*ss**2)/d-c*S0*ss)==0
E,T0,T1,T2,a,b,H,rho,chi,P0,P1,Id=s.symbols('E T0 T1 T2 a b Ho rho chi p0 p1 Id')
f=H*E/rho+a*T0+b*T1
g=H*E*(1-rho)/rho+a*(T0-T1)+b*(T1-T2)
assert s.expand(g-(1-rho)*f-a*(rho*T0-T1)-b*(rho*T1-T2))==0
L=P0*T1+P1*T2-F(4,3465)*Id
assert s.factor(L.subs({T1:rho*T0,T2:rho**2*T0}).subs(T0,-E/(rho*chi))
                +(P0+P1*rho)*E/chi+F(4,3465)*Id)==0
print('actual rank-two clock/primitive comparison and full-slot overlap verified')
print('true midpoint RHS coefficient 4/3465; degree-three positive contact quadrature uses G2')
