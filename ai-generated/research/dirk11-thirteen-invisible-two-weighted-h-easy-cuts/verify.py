"""Independent exact scalar receipts for the two easy fourth-head cuts."""
import sympy as s
X,u,v=s.symbols("X u v")
P=X*(X-u)*(X-v)
I=s.integrate(P,X)
J=s.integrate(X*P,X)
d=s.factor(I.subs(X,u)*J.subs(X,v)-I.subs(X,v)*J.subs(X,u))
assert s.expand(d-u**3*v**3*(u-v)**3/120)==0
assert s.expand(I.subs(v,u/2)-X**2*(X-u)**2/4)==0
assert s.expand(J.subs({X:u,v:u/2})+u**5/120)==0
for k,old in enumerate([0,1,3*u/2],1):
    assert s.cancel(old-(6/u**3)*u**k*u/2+(6/u**3)*u**(k+1)/(k+1))==0
for z in (1,2):
    assert 6-z-2*2==2-z
print("Exact two-read determinant, doubled-node primitive, removed-G coefficients, and q=2 slot count")
