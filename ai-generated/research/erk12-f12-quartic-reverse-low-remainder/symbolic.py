"""Exact orthogonality, base mass cancellation and stationary high sign expression."""
from sympy import Poly, Rational as Q, div, rem, symbols
X,h=symbols("X h")
T=1-X
J5=X**5-Q(5,2)*X**4+Q(25,11)*X**3-Q(10,11)*X**2+Q(5,33)*X-Q(1,132)
def J(f):
    return sum(c*X**(i+1)/(i+1)for (i,),c in Poly(f,X).terms())
def I(f):return J(f).subs(X,1)
H=I(X*T*J5**2)
assert H>0
assert all(I(X*T*J5*X**k)==(H if k==5 else 0)for k in range(6))
print("monic Jacobi moments cancel all six off-unit stationary cardinals; positive norm",H)
S,R=div(J5,X-h,X);assert (R-J5.subs(X,h)).expand()==0
K5=X*S;K6=X*J5
for k in range(4):
    assert div(I(T**(k+1))-J(T**(k+1)),T,X)[0].expand()==(T**(k+1)/(k+2)).expand()
    left=I(T**(k+1)*(J(K5)-K6/6))*(k+2)
    right=I(X*T*S)*(1-h)**(k+1)
    assert rem(left-right,J5.subs(X,h),h)==0
print("four exact stationary high integrals agree with the positive Gauss-cardinal expressions")
