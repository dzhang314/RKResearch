"""Exact fixed F14 lower-moment injectivity at both ordinal tests."""
import sympy as S
x=S.symbols("Z")
h,e=S.Rational(4,5),S.Rational(2,5)
Z=S.Poly(9240*x**4-28980*x**3+32570*x**2-15202*x+2379,x)
def J(n,a,b):return S.Poly(S.jacobi(n,a,b,2*x-1),x).monic().as_expr()
A=S.Matrix([[J(n,0,1).subs(x,t)for n in (5,6)]for t in (h,e)]).det()
assert A==S.Rational(13703,70898437500)
B=S.Matrix([[J(n,1,1).subs(x,t)for n in (4,5,6)]for t in (h,e,h*x)]).det()
C=S.Poly(B,x).clear_denoms()[1].primitive()[1]
assert C.as_expr()==S.expand((x-1)*(2*x-1)*(13339392*x**4-30338880*x**3+20972400*x**2-4594500*x+250625))
assert S.gcd(C,Z)==1
print("original X-weight two-clock minor",A)
print("original X(1-X)-weight three-clock determinant is coprime with the actual last-horizon quartic")
