"""Exact opening polynomials for the active-h continued construction."""
import sympy as S
from fractions import Fraction as Q
from formula import Js
X,e=S.symbols("X e")
H={n:S.Poly(S.jacobi(n,0,1,2*X-1),X).monic().as_expr()for n in (2,3,4)}
def I(P,x):return S.integrate(P,(X,0,x))
W=100*e**4-460*e**3+819*e**2-672*e+210
be=-5*(540*e**5-2753*e**4+5660*e**3-5850*e**2+3000*e-600)/(18*W)
ga=25*(e-1)**4*(15*e**2-24*e+10)/(7*W)
K5=X*(H[4]+be*H[3]+ga*H[2])
for j in (0,1):
    assert S.cancel(I(X**j*K5,1))==0
    assert S.cancel(I(X**j*(X-1)*K5,e))==0
for n,v in zip((4,5,6),Js(Q(1)),strict=True):
    p=S.Poly(S.jacobi(n,1,1,2*X-1),X).monic()
    assert [S.Rational(t.numerator,t.denominator)for t in v]==[p.nth(j)for j in range(n+1)]
print("exact normalized h/e causal primitive identities and all three monic Jacobi polynomials")
