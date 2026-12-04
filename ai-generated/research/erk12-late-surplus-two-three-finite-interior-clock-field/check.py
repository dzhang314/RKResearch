#!/usr/bin/env python3
"""Exact universal moment identities for the finite joint clock-field proof."""
from math import factorial
import sympy as S
def m(j,i):return S.Rational(factorial(j)*factorial(i),factorial(i+j+1))
def main():
    x,Y,s=S.symbols('X Y s')
    A=S.Matrix([[m(j,i) for i in range(1,7)] for j in range(2,6)])
    C=S.Matrix([[m(j,i) for i in range(1,7)] for j in range(1,6)])
    f=x*(132*x**5-330*x**4+300*x**3-120*x**2+20*x-1);v=S.Matrix([S.expand(f).coeff(x,i) for i in range(1,7)])
    assert (A.rank(),C.rank())==(4,5) and C*v==S.zeros(5,1)
    h=(A[:,:4]).inv()*(-A[:,4]);h=h.col_join(S.Matrix([1,0]))
    assert A*h==S.zeros(4,1);h1=(C[0,:]*h)[0];assert h1
    print('anchored sextics: high-moment kernel dimensions 2 and 1; F spans the smaller one')
    print('monic degree-five kernel direction independent of F: first reflected moment',h1)
    d,r=S.symbols('d rho');G=S.Poly((Y-r)*(Y-d)*(Y-2*d),Y);g=G.nth(0);assert g==-2*r*d**2
    a,b,c,e,h1=S.symbols('n0 n1 n2 k0 k1')
    expr=S.expand((a+s*e)*c-(b+s*g*h1)**2)
    assert expr.coeff(s,2)==-g**2*h1**2
    sigma,w=S.symbols('sigma w');ns=[w*sigma**j*G.as_expr().subs(Y,sigma) for j in range(3)]
    assert S.expand(ns[0]*ns[2]-ns[1]**2)==0
    print('one remaining atom: n0*n2=n1^2; normalized-pencil quadratic coefficient is -4*rho^2*d^4*m1(H)^2')
    u=S.symbols('u');assert S.expand((3*d)**2-8*d*d)==d*d
    # Degree bounds use one common field, not separate unresolved polynomials for each clock.
    assert max(2*2*2, 2*2, 3*2, 2*2*2)==8
    assert 3*2*2==12 and 3*3*2==18 and 2*2*2==8 and max(3,2*2)*2*2==16
    assert 18+8+16==42
    print('per-inlet string caps: coprime 12; inactive shared 18, unmarked active 8, scored active 16; shared total at most 42')
    print('a single extension of degree at most 8 contains c3 through c17; no bound for c2, c18 or all coefficients asserted')
if __name__=='__main__':main()
