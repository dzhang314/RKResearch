#!/usr/bin/env python3
"""Exact four physical reverse rows in the rational r=1/2 chart."""
from sympy import Matrix, Rational as R, cancel, symbols

def verify():
    b=symbols("b")
    P=-(1+b)/(4*b)
    L=-24*b/(343*(1+b))
    A=Matrix([[R(1,2),0,0,0],[1,0,0,0],[1-P,P,-R(1,2),0],
              [R(48,49)-L,-R(6,49),L,0]])
    X=Matrix([R(1,2),1,R(1,2),R(6,7)])
    U=Matrix([1,0,-1/b,0])
    H=Matrix([0,1,5*(1+b)/(4*b),R(360,343)])
    xp=lambda n:X.applyfunc(lambda r:r**n)
    assert all(cancel(t)==0 for t in A*Matrix([1]*4)-X)
    assert all(cancel(t)==0 for t in A*X-xp(2)/2-U/8)
    assert all(cancel(t)==0 for t in A*xp(2)-xp(3)/3-(U-H)/12)
    assert all(cancel(t)==0 for t in A*xp(3)-xp(4)/4-3*U/64-
               H.multiply_elementwise(X/40-Matrix([R(3,20)]*4)))
    assert all(cancel(t)==0 for t in A*U-U/2-H)
    assert all(cancel(t)==0 for t in A*H-R(7,5)*H.multiply_elementwise(X-Matrix([1]*4)))
    print("four original physical reverse rows: exact scalar/vertical/marked identities")
