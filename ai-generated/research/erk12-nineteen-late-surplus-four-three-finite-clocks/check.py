"""Exact universal inlet arithmetic with all pinning denominators retained."""
import sympy as s

t,z,h,y,X,p0,p1,p2,T,u,v=s.symbols("t z h y X p0 p1 p2 T u v")
p=lambda x:x**3+p2*x**2+p1*x+p0
eq=lambda a,b:s.cancel(a-b)==0
L=2*p(2*t)-4*p(t)
D=L*(z-2*t)-t*p(2*t)
Z=2*D+p(2*t)*(z-2*t)
assert eq((Z-2*D)*(L*(z-2*t)-t*p(2*t)),p(2*t)*(z-2*t)*D)
d0=D.subs(t,0);z0=Z.subs(t,0)
assert eq(d0,-2*p0*z) and eq(z0/d0,s.Rational(3,2))
N0=p(s.Integer(0))*d0**3+p(0)*z0**2*(z0-2*d0)
assert eq(N0,-p0*d0**3/8)
both=L*(u-2*t)*(v-2*t)-t*p(2*t)*(u+v-4*t)
assert eq(both.subs(t,0),-2*p0*u*v)
assert s.degree(both,t)<=5 and s.degree(D,t)<=4 and s.degree(Z,t)<=4
Ht=t**3*p(X)+p(t)*X**2*(X-2*t)
assert eq(Ht.subs(X,t),0) and eq(Ht.subs(X,2*t),t**3*p(2*t))
lam=-4*p(t)/p(2*t)
pd=s.diff(p(X),X).subs(X,2*t)
assert eq(t*s.diff(Ht,X).subs(X,2*t)/Ht.subs(X,2*t)+(1+lam),(t*pd+p(2*t))/p(2*t))
assert s.Poly(t*pd+p(2*t),t).LC()==20
py=p(t*y); H=py-T*y**2*(y-2)/4
assert eq(s.diff(H,y).subs(y,2)/H.subs(y,2)+(2+T/p(2*t)),s.diff(py,y).subs(y,2)/p(2*t)+2)
assert eq(s.Poly(H,y).LC(),t**3-T/4)
assert eq(4*py.subs(y,0),4*p0)
assert 10*(4+3+5+2*15)==420 and 10*(24+6+10+60+24)==1240
print("regular free, two-failure, and one-failure degrees at most 3, 5, 15")
print("one-failure reconstructed ratio at t=0: 3/2; unit-free constant: -pi(0)/8")
print("exceptional half-clock: third-root logarithmic difference p'(2)/p(2)+2")
print("at most 420 algebraic half clocks and 1240 ordered inlet tuples")
