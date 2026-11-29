#!/usr/bin/env python3
import sympy as S
x,u,a,b,z,E,H=S.symbols("x u a b z E H")
J=lambda f,z:S.integrate(f,(x,0,z))
U=x*(x-a)*(x-b)*(x-u)
B1=x**2*(x-u)**2*(2*x-u)/10
B2=x**3*(x-u)**2*(5*x-2*u)/30
def reduce_ab(p):
    return S.rem(S.expand(p).subs(b,u-a).expand(),5*a*(u-a)-u*u,a).expand()
assert reduce_ab(J(U,x)-B1)==0
assert reduce_ab(J(x*U,x)-B2)==0
P=x*x/4-(a+b)*x/3+a*b/2
V=S.diff((x-a)*(x-b)*(x-u),x)
G=S.Poly(E*P-H*V,x)
coeffs=G.all_coeffs()
assert all(S.expand(y)==0 for y in [coeffs[0]-(E/4-3*H),
      coeffs[1]+E*(a+b)/3-2*H*(a+b+u),
      coeffs[2]-E*a*b/2+H*(a*b+u*(a+b))])
L1=(x-u)/10
L2=(x-u)*(5*x-u)/30
assert S.expand(300*(B1*L2-B2*L1)-x*x*(x-u)**3*(5*x*x-5*u*x+u*u))==0
assert reduce_ab(5*x*x-5*u*x+u*u-5*(x-a)*(x-b))==0
print("four-debut quadratic, primitive fits and final scalar eliminant passed")
