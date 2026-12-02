#!/usr/bin/env python3
"""Exactly prove the scalar derivative kernel and all four real incoming quotient conditions."""
import sympy as s
x,L,A,B,C,D,E=s.symbols("x L A B C D E",real=True)
q=L*D+E*x
F=x**6+A*x**5+B*x**4+C*x**3+D*x*x+q
M=x**5+A*x**4+(B-L)*x**3+(C-A*L)*x*x+(D-B*L)*x+E-C*L
assert s.expand(x**3*M-(x*x-L)*F-L*q)==0
ls=[L,0,L**2,0,L**3]
def eq(a,b=0):
    assert s.cancel(a-b)==0,(a,b)
for k in range(5):
    m=-x**(k+1)-sum(ls[j]*x**(k-1-j)for j in range(k))
    aa=s.integrate(x*m,x)/x
    P=s.Poly(aa,x)
    W=P.as_expr()*(1/x-L/x**3)
    terms=s.Poly(s.expand(W*x**3),x)
    c=sum(terms.nth(j)*x**(j-3)for j in range(3,terms.degree()+1))
    eq(terms.nth(2),ls[k]/3)
    lam,ga=1-L,s.Rational(1,2)
    eq((lam*(ga*m-aa)+ga*x**k+c).subs(x,1),ls[k]/6)
print("Exact Laurent division at five contacts derives the full degree-four outputs and all four original eighth actions.")
T=s.symbols("T",nonzero=True)
eq((1/x-L*T**2/x**3-(1-L)/T)/(x-T),-(1-L)/(T*x)+L/x**2+L*T/x**3)
alpha=s.symbols("alpha")
J4=x**4-32*x**3/13+28*x*x/13-112*x/143+s.Rational(14,143)
J5=x**5-3*x**4+24*x**3/7-24*x*x/13+6*x/13-s.Rational(6,143)
ip=lambda p:s.integrate(s.expand(x**4*(1-x)*p),(x,0,1))
for j,p in ((4,J4),(5,J5)):
    assert all(ip(p*x**k)==0 for k in range(j)) and ip(p*p)>0
R=x*(x-1)*(J5+alpha*J4)
m=[s.integrate(s.expand(R*x**j),(x,0,1))for j in range(7)]
m0,m1,m2=m[:3]
eq(m0,s.Rational(1,8008)-alpha/2002)
eq(m1,s.Rational(1,126126)-alpha/24024)
eq(m2,s.Rational(1,2522520)-alpha/360360)
assert m[3:]==[0]*4
g=m1*m1-m0*m2
eq(g,(441*(alpha-s.Rational(1,6))**2+s.Rational(19,4))/1272621430080)
ell=m1*m1/g;eta=m2/m1;Theta=m1/ell
eq(-Theta*(1-ell)/eta,m0)
eq(Theta*ell,m1)
eq(Theta*ell*eta,m2)
print("Exact Jacobi pencil, signed scalar functional, and all seven cardinal moment identities passed.")
