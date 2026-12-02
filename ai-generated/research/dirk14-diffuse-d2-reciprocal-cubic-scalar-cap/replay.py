#!/usr/bin/env python3
import sympy as s
x,a,t,b0,b1,b3,b4,b5=s.symbols("x a t b0 b1 b3 b4 b5")
J4=x**4-32*x**3/13+28*x**2/13-112*x/143+s.Rational(14,143)
J5=x**5-3*x**4+24*x**3/7-24*x**2/13+6*x/13-s.Rational(6,143)
inner=lambda p:s.integrate(s.expand(x**4*(1-x)*p),(x,0,1))
for j,p in ((4,J4),(5,J5)):
    P=s.Poly(p,x)
    assert P.degree()==j and P.is_monic
    assert all(inner(p*x**k)==0 for k in range(j))
    assert inner(p*p)>0
q=b0+b1*x
F=q+b3*x**3+b4*x**4+b5*x**5+x**6
num,den=s.cancel(q/F-1).as_numer_denom()
assert s.Poly(num,x).nth(0)==s.Poly(num,x).nth(1)==s.Poly(num,x).nth(2)==0
assert s.Poly(den,x).nth(0)==b0
for j in range(7):
    p=x**j
    R=-p*(1/t+x/t**2+x**2/t**3)
    z=s.Poly(s.expand(R),x).nth(2)
    assert z==(-1/t**(3-j) if j<=2 else 0)
print("The seven literal cardinal contacts force the exact Taylor moment ratio; all four high tests give the monic Jacobi pencil.")

R=x*(x-1)*(J5+a*J4)
m=[s.integrate(s.expand(R*x**j),(x,0,1))for j in range(3)]
ee=[s.Rational(1,8008)-a/2002,s.Rational(1,126126)-a/24024,
    s.Rational(1,2522520)-a/360360]
assert all(s.expand(p-q)==0 for p,q in zip(m,ee))
assert s.factor(m[0]*m[2]-m[1]**2+(441*a*a-147*a+17)/1272621430080)==0
assert s.expand(441*(a-s.Rational(1,6))**2+s.Rational(19,4)-(441*a*a-147*a+17))==0
print("The exact real moment determinant is strictly negative on the whole pencil; no scalar attachment on the stated eighth branch.")
