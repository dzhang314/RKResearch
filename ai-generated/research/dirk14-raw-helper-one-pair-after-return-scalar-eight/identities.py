#!/usr/bin/env python3
"""Exact monomial-head leading identities and Jacobi reduction."""
from sympy import Matrix, Poly, Rational as Q, cancel, expand, factor, integrate, rem, symbols

Y,w,z,S,T,U,V,a,b=symbols("Y w z S T U V a b")
J=lambda f:Poly(f,Y).integrate().as_expr()
P4=Y**4-S*Y**3+T*Y**2-U*Y+V
P5=(Y-z)*P4
M=Y*P4; F=Y*P5
Rs=Poly(rem(cancel(J(M)/Y),P4,Y),Y)
C3=-Rs.nth(2)+(w-S)*Rs.nth(3)
d=w/F.subs(Y,w)
R=cancel((Y-d*F)/(Y-w))
I=Poly(rem(cancel((Y-w)*J(R)/Y),P5,Y),Y)
N4=2*S*S+S*w-S*z-5*T-3*w*w+w*z+2*z*z
N3=2*S**3-2*S*S*w+2*S*S*z-5*S*T-5*S*w*w+3*S*w*z+2*S*z*z+8*T*w-8*T*z+5*w**3-5*w*w*z
den=60*(z-w)*P4.subs(Y,w)
assert cancel(I.nth(4)+N4/den)==0
assert cancel(I.nth(3)-d*C3-N3/den)==0
T0=(2*S*S+S*w-S*z-3*w*w+w*z+2*z*z)/5
assert cancel(N3.subs(T,T0)+(z-w)*(-S+w+4*z)**2/5)==0
assert cancel(T0.subs(z,(S-w)/4)-(S-w)*(3*S+5*w)/8)==0
A=symbols("A")
assert cancel(((T0+S*z).subs(z,(S-w)/4)).subs(S,(4*A+w)/5)-(A-w)*(2*A+3*w)/5)==0
print("Both original monomial-head leading coefficients factor, giving the moved physical quartic and fifth label.")

def jac(n):
    M=Matrix([[Q(1,i+j+2)for j in range(n)]for i in range(n)])
    C=M.inv()*Matrix([-Q(1,i+n+2)for i in range(n)])
    p=Y**n+sum(t*Y**i for i,t in enumerate(C))
    inner=lambda v:integrate(Y*v,(Y,0,1))
    assert all(inner(Y**i*p)==0 for i in range(n))
    return Poly(p,Y),inner(p*p)
J4,h4=jac(4);J5,h5=jac(5);J6,h6=jac(6)
m=a-J5.nth(4)
n5=a-J6.nth(5)
n4=b-J6.nth(4)-n5*J5.nth(4)
den=26*a*a+84*a-26*b+105
alpha=315/(3146*den)
beta=-21*(11*a+30)/(143*den)
assert cancel(beta*h5+alpha*m*h4)==0
assert cancel(h6+beta*n5*h5+alpha*n4*h4)==0
assert cancel(h4*(n4-m*n5)*alpha+h6)==0
Q6=J6.as_expr()+beta*J5.as_expr()+alpha*J4.as_expr()
assert cancel(Q6.subs(Y,1)-(13*a*a+39*a-13*b+45)/(858*den))==0
f=(1716*a+4290)*Y**5+(-4290*a-10830)*Y**4+(3900*a+9960)*Y**3+(-1560*a-4040)*Y**2+(260*a+685)*Y-13*a-35
assert cancel(Q6.subs(b,a*a+3*a+Q(45,13))-(Y-1)*f/(858*(2*a+5)))==0
assert 39**2-4*143*45<0
print("Equal H-cardinals and two scalar hull moments yield the exact affine Q5 pencil after the required old root 1.")
