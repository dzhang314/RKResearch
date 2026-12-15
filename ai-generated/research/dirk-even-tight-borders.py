"""Exact normalizations for the even equality-case filter."""
import sympy as s

if not __debug__:
    raise RuntimeError("Assertions are the certificate.")

x=s.Symbol("x")
for q in range(6, 11):
    L=s.legendre(q, 2*x-1).expand()
    K=(x*L.diff(x)).expand()
    D=s.cancel((-1)**(q-1)*(x**q*(1-x)**q).diff(x, q-1)/
               (s.factorial(q-1)*x*(1-x))).expand()
    assert s.expand(K-(q+1)*x*D)==0
    assert all(s.integrate(K*x**j,(x,0,1))==1 for j in range(q))
    read=s.integrate(s.expand(K*K.subs(x,1-x)),(x,0,1))
    assert -read==(-1)**q*s.Rational(q*(q+1),2*q+1)
    if q==7:
        assert -read==-s.Rational(56,15)
        assert K==56*x-1512*x**2+12600*x**3-46200*x**4+83160*x**5-72072*x**6+24024*x**7
print("PASS: exact two-sided cardinal profiles and first unpaid pairing")
