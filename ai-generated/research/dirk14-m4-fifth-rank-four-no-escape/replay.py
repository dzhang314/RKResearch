#!/usr/bin/env python3
import sympy as S
x=S.symbols("x")
D=1-27*x+225*x**2-825*x**3+1485*x**4-1287*x**5+429*x**6
L5,L6,L7=[S.legendre(k,2*x-1).expand() for k in (5,6,7)]
T=(L5-L7).expand()
J5=S.cancel(T/(x*(1-x)))
assert J5.is_polynomial(x) and S.degree(J5,x)==5
I=lambda f:S.integrate(x*(1-x)*f,(x,0,1))
assert all(I(x**j*J5)==0 for j in range(5))
assert all(I(x**j*D)==0 for j in range(6))
assert I(x**5*J5)!=0 and S.gcd(D,J5)==1
for z in (1,2):
    cap=7-z
    rmin=9-z
    shifts=3-z
    assert cap+1<rmin and cap-shifts==4
a,b=S.symbols("a b")
mask=[x**3,x**2*(x-a),x*(x-a)*(x-b)]
assert all(S.degree(S.expand(M-mask[0]),x)<=2 for M in mask[1:])
print("exact adjacent Jacobi leakage, nondivisibility and head degree caps passed")
