#!/usr/bin/env python3
import sympy as S
x,y,r,s=S.symbols("x y r s")
V=S.Matrix([1,x]); W=S.Matrix([1,y])
assert S.expand((r*V*V.T+s*W*W.T).det()-r*s*(x-y)**2)==0
P1=(x-1)/18; R0=-S.Rational(1,18)
P2=(18*x-2)*P1/14
R1=((18*x-2)*R0-(x-1))/14
assert S.expand(R0*P2-R1*P1-(x-1)**2/252)==0
assert S.expand(252*R1-(-36*x+20))==0
print("weighted five-debut rank-one update and final scalar eliminant passed")
