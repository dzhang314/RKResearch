from fractions import Fraction as F
from math import comb
from sys import argv
mode=argv[1]
assert mode in ('standard','direct')
import sympy as S
x=S.symbols('x')
L=sum((-1)**(7-i)*comb(7,i)*comb(7+i,i)*x**i for i in range(8))
assert S.expand(S.diff(x*(1-x)*S.diff(L,x),x)+56*L)==0
I=S.integrate(x*L,(x,0,x)) if mode=='direct' else sum(c*x**(i+2)/S.Integer(i+2) for (i,),c in S.Poly(L,x).terms())
assert S.expand(54*I-x*(1-x)*S.diff(L,x)*(S.Rational(1,56)-x)-x*(1-x)*L)==0
assert L.subs(x,S.Rational(1,56))==-S.Rational(47128151943,215886856192)
print('Exact shifted Legendre endpoint integral and nonzero value at 1/56 checked.')
