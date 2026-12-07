#!/usr/bin/env python3
"""Exact characteristic-zero certificate for the moving degree-seven mesh."""
import sympy as S

x,t,u=S.symbols('x t u')
J6=1716*x**6-5544*x**5+6930*x**4-4200*x**3+1260*x**2-168*x+7
J7=6435*x**7-24024*x**6+36036*x**5-27720*x**4+11550*x**3-2520*x**2+252*x-8

def moment(f,j):
    P=S.Poly(f,x,domain=S.QQ)
    return sum(P.nth(i)/S.Integer(i+j+2) for i in range(P.degree()+1))

assert all(moment(J6,j)==0 for j in range(6))
assert all(moment(J7,j)==0 for j in range(7))
assert S.gcd(J6,J7)==1
print("Exact x-weighted degree-six/seven orthogonality and adjacent gcd verified.")

# The two repeated-contact conditions, after scaling by t, determine
# the two lower coefficients of the monic cubic with three other roots.
U,V=S.symbols('U V')
C=x**3+u*x**2+U*x+V
sol=S.solve([S.integrate(x*(x-1)*C,(x,0,1)),
             S.integrate(x**2*(x-1)*C,(x,0,1))],[U,V])
assert sol=={U:-u-S.Rational(6,7),V:u/5+S.Rational(8,35)}
Cscaled=x**3+u*t*x**2+sol[U]*t**2*x+sol[V]*t**3

# Specialize only exact polynomial coefficients, never an unknown clock.
J6t,J7t=J6.subs(x,t),J7.subs(x,t)
K=S.div(J6t*J7-J7t*J6,x-t,x)
assert K[1]==0
R=S.Poly(S.rem(K[0],Cscaled,x),x)
eqs=[S.Poly(R.nth(i),t,u,domain=S.QQ).clear_denoms()[1].primitive()[1].as_expr()
     for i in range(3)]
assert [S.degree(f,u) for f in eqs]==[4,4,4]
assert [S.Poly(f,t,u).total_degree() for f in eqs]==[16,15,14]
res=[S.Poly(S.resultant(eqs[i],eqs[j],u),t,domain=S.QQ)
     for i,j in ((0,1),(0,2),(1,2))]
assert [p.degree() for p in res]==[92,88,84]
g=S.gcd(S.gcd(res[0],res[1]),res[2]).monic()
assert g==S.Poly(t**16*J6t**4,t,domain=S.QQ).monic()
print("Three exact pair-resultant degrees: 92, 88, 84.")
print("Their monic gcd is the monic normalization of t^16 J6(t)^4.")
