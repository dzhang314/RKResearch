#!/usr/bin/env python3
from fractions import Fraction as Q
import sympy as S
A=S.Matrix([[0,0,0,0,0],[S.Rational(1,4),0,0,0,0],[-S.Rational(5,4),2,0,0,0],[-11,S.Rational(27,2),-S.Rational(3,2),0,0],[-S.Rational(4,11),S.Rational(59,66),-S.Rational(1,22),S.Rational(1,66),0]])
b=S.Matrix([-S.Rational(1,15),S.Rational(14,15),S.Rational(14,15),-S.Rational(1,15),-S.Rational(11,15)]);c=A*S.ones(5,1);C=S.diag(*c);h=lambda n:c.applyfunc(lambda t:t**n)
values=[(S.ones(5,1),1),(c,Q(1,2)),(h(2),Q(1,3)),(A*c,Q(1,6)),(h(3),Q(1,4)),(C*A*c,Q(1,8)),(A*h(2),Q(1,12)),(A**2*c,Q(1,24)),(A*h(3),Q(1,20)),(A*C*A*c,Q(1,40)),(A**2*h(2),Q(1,60)),(A**3*c,Q(1,120))]
for w,v in values: assert (b.T*w)[0]==v
alpha,beta,gamma,delta=map(S.Rational,['4/15','-16/15','4/5','-1/33'])
assert alpha*c+beta*h(2)+gamma*A*c+delta*S.eye(5)[:,4]==S.eye(5)[:,3]
r1=(b.T*h(4))[0]-Q(1,5);r2=(b.T*C**2*A*c)[0]-Q(1,10);assert r1==-Q(13,960) and r2==-Q(1,40)
assert b[4]*A[4,3]*(1-c[4])==beta*r1+gamma*r2==-Q(1,180)
print('All twelve retained tree conditions, expansion of e4 and two omitted residuals verified over Q.')
