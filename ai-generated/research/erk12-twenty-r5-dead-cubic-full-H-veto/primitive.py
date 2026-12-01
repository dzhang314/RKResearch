"""Exact first- and second-receiver gates for the dead cubic branch."""
import sympy as s
Y,l,t,p,q=s.symbols("Y ell t p q")
I=lambda f,x:s.integrate(f,(Y,0,x))
F=s.Rational
sig=Y**3-p*Y**2-q*Y
sol=s.solve([I(sig,l),I(Y*sig,l)],(p,q))
assert sol=={p:F(6,5)*l,q:-F(3,10)*l**2}
sigma=sig.subs(sol)
assert sigma.subs(Y,l)==l**3/10
J=Y**2-2*l*Y/3
assert I(J,l)==I(sigma,l)==I(Y*sigma,l)==0
f=J-F(10,3)*sigma/l
assert s.expand(f.subs(Y,l))==0
assert s.factor(I(f,t)+5*t**2*(t-l)**2/(6*l))==0
print('first row fixes cubic and quadratic shapes, with sigma(ell)=ell^3/10')
print('actual second-row donor-null primitive = -5 t^2 (t-ell)^2 / (6 ell)')
f=Y*(Y-l);g=Y*f
actual=I(f,t)*I(g,l)-I(g,t)*I(f,l)
assert s.expand(actual-l**3*t**2*(t-l)**2/24)==0
print('optional lower H-rank/full-quartic gate = ell^3 t^2 (t-ell)^2 / 24')
