#!/usr/bin/env python3
"""Original repeat row and scalar polynomial identities."""
from sympy import Matrix, Poly, Rational as Q, cancel, integrate, jacobi, symbols

def verify():
    s,t,a,b,h,x=symbols("s t a b h x")
    pool=a+b
    cc=t*t/(2*(t-s)); r=-pool*s*s/(2*b*(t-s))
    z=a*b/pool*(h-r/b)
    mat=Matrix([[s,0,0],[cc,t-cc,0],[z,r,s-r-z]])
    X=Matrix([s,t,s]); U=Matrix([1/a,0,-1/b]); H=Matrix([0,cc/a,h])
    assert all(cancel(c)==0 for c in mat*Matrix([1,1,1])-X)
    assert all(cancel(c)==0 for c in mat*U-H-s*U)
    assert all(cancel(c)==0 for c in mat*X-X.applyfunc(lambda a:a*a/2)-Q(1,2)*a*s*s*U)
    mu=a*(t-s)*(t-3*s)/3
    C=mat*X.applyfunc(lambda a:a*a)-X.applyfunc(lambda a:a**3/3)-Q(2,3)*a*s**3*U-mu*H
    assert cancel(C[0])==cancel(C[1])==0
    assert cancel(C[2]-pool*s*s*(s-3*t)/(6*b)+mu*h)==0
    lam=Poly(x*(x-1)*jacobi(6,1,1,2*x-1),x)
    l7=Poly((1-x)*jacobi(6,1,0,2*x-1),x)
    assert lam.degree()==8 and l7.degree()==7
    for j in range(6):
        assert integrate(x**j*lam.as_expr(),(x,0,1))==0
        assert integrate(x**j*l7.as_expr(),(x,0,1))==0
    assert -integrate(x**6*lam.as_expr(),(x,0,1))/lam.LC()==Q(1,154594440)
    print("original three-row reverse and exact scalar correction identities")
