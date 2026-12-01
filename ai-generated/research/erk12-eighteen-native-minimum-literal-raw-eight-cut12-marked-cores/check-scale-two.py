from sympy import Poly, expand, symbols

x=symbols("x")
D=132*x**5-330*x**4+300*x**3-120*x**2+20*x-1
C=37376-1512000*x+15469440*x**2-50899200*x**3+51870720*x**4
E=-38293+727800*x-2701920*x**2+3616800*x**3-1620960*x**4
assert Poly(expand(C*D+E*D.subs(x,2*x)-917),x).is_zero
assert expand(D.subs(x,1-x)+D)==0
assert D.subs(x,2)==903
print("exact integer scale-two Bezout, D(2), and reflection all pass")
