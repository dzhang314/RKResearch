#!/usr/bin/env python3
import sympy as S
a,b,c,x=S.symbols("a b c x")
ra=a**3/(6*(a-1))
da=a*(2*a-3)/(6*(a-1))
assert S.cancel((da*a**3-a**4/4)/ra-a*(a-3)/2)==0
assert S.expand(a*(a-3)/2+(a+b)-a*b-(a-1)*(a/2-b))==0
P=x*(x-a)*(x-b)
J=lambda p,z:S.integrate(p,(x,0,z))
D=S.Matrix([[J(P,z),z*J(P,z),J(x*P,z)] for z in [a,b,c]]).det()
out=c*(a*a+b*b-4*a*b)+a*b*(a+b)
assert S.factor(D-a**3*b**3*c*c*(a-b)*(a-c)*(b-c)*out/1440)==0
s,p=S.symbols("s p")
assert S.solve([S.Rational(1,4)-s/3+p/2,S.Rational(1,5)-s/4+p/3],
               [s,p])=={s:S.Rational(6,5),p:S.Rational(3,10)}
print("exact rank-three fifth entry, third clock determinant and singular Gauss case passed")
