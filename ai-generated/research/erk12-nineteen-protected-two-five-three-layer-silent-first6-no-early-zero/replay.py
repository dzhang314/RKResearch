#!/usr/bin/env python3
"""Two literal zero-clock positions before the corrected-silent clean6."""
import sympy as s

X,a,b,c,v=s.symbols('X a b c v')
F=s.factor
R=s.Rational
h=lambda x:10*x*x-12*x+3
L=-a*a/(2*h(a))
D=lambda x:L*h(x)
m1=lambda x:D(x)+s.sympify(x)**2/2
rhob=(a*m1(b)-b**3/3)/D(b)
rho=2*X/3+(rhob-2*b/3)*(X-a)/(b-a)
ell=-a*m1(b)/(2*(b-a)*D(b))
m2=lambda x:s.sympify(x)**3/3+rho.subs(X,x)*D(x)
u=(b*m1(X)-m2(X))/(a*(b-a))
w=(m2(X)-a*m1(X))/(b*(b-a))
G=F(u*D(a)+w*D(b)-ell*(X-a)*D(X))
assert F(G.subs(X,0)+3*a*a*(10*a*b-3)*(4*a*b-a-b)/(4*h(a)**2*h(b)))==0
assert F(ell+3*(4*a*b-a-b)/(2*a*h(b)))==0

# Actual fourth clock 0, and the already nonstationary lower primitive.
bb=R(3,10)/a
U0,V0=[F(t.subs(X,0).subs(b,bb)) for t in (u,w)]
T0=s.interpolate([(a,0),(bb,F((m1(b)*D(a)/D(b)).subs(b,bb))),
                 (0,F((U0*a*D(a)+V0*bb*D(bb))/D(0)))],X)
g4=F((u*a*D(a)+w*b*D(b)).subs(b,bb)-T0*D(X))
assert F(g4+X**2*a*(a-X)*(10*X*a-3)/(6*h(a)))==0

# Actual fifth clock 0. Its earlier scalar donors at a,b,c are nonzero.
Ba=a*a/2
Bb=F((a*a*m1(b)-b**4/4)/D(b))
Bc=F((u.subs(X,c)*a**3+w.subs(X,c)*b**3-c**4/4)/D(c))
B=s.interpolate([(a,Ba),(b,Bb),(c,Bc)],X)
M1,M2,M3=D(0),m2(0),D(0)*B.subs(X,0)
alpha0=-(M3-(a+b+c)*M2+(a*b+a*c+b*c)*M1)/(a*b*c)
A5=F(L*(-12+10*rho.subs(X,0)-3*alpha0)+ell*a)
assert F((a*(5*a-3)*h(b)-b*(5*b-3)*h(a))/(a-b)
         +3*(10*a*b-5*a-5*b+3))==0
for first in (a,b,c):
    other=[x for x in (a,b,c) if x!=first]
    e,f=other
    denom=5*(2*e-1)
    repl=(5*e-3)/denom
    g=F(s.fraction(G.subs(X,c))[0].subs(first,1).subs(f,repl))
    j=F(s.fraction(A5)[0].subs(first,1).subs(f,repl))
    g0,j0=[s.fraction(x)[0] for x in (g,j)]
    assert s.Poly(s.gcd(g0,j0),e).monic()==s.Poly(h(e),e).monic()
print("silent clean6: actual raw4/zero forbidden by marked roots; all three raw5/zero gcds h")
