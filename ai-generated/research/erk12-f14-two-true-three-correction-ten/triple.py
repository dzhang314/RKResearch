"""Exact optional affine gate and all-three-truthful obstruction."""
import sympy as S
X,e,s,t,g0,g1,g2=S.symbols("X e s t g0 g1 g2")
J={j:S.Poly(S.jacobi(j,0,1,2*X-1),X).monic().as_expr()for j in (3,4)}
A={j:[S.integrate(X**(k+1)*(1-X)*P,(X,0,e)) for k in range(2)]for j,P in J.items()}
d=A[4][0]*A[3][1]-A[4][1]*A[3][0]
assert S.expand(d+e**6*(e-1)**6*(15*e**2-24*e+10)/35280)==0
assert S.expand(15*e**2-24*e+10-(15*(e-S.Rational(4,5))**2+S.Rational(2,5)))==0
g=lambda y:g0+g1*y+g2*y*y
assert S.expand(t*t*g(s)-s*(3*t-2*s)*g(t)-(s-t)*((t*t*g2+2*g(t))*s-t*g0))==0
print("exact all-three-truthful Jacobi determinant: real quadratic factor positive")
print("exact noncollision factor of the original five-raw chronology gate")
