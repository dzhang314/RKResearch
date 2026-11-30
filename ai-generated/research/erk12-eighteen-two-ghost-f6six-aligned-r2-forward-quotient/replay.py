#!/usr/bin/env python3
"""The five fixed Lobatto-node profile checks, by exact polynomial division."""
import sys
import sympy as s

x=s.symbols("x")
D=132*x**5-330*x**4+300*x**3-120*x**2+20*x-1
U=x*x*s.diff(D,x)
FT=x*D
R=s.Rational
b=R(7,12)
J=lambda f:s.integrate(f,x)
assert D.subs(x,b)==R(1811,20736)
assert J(FT).subs(x,1)==R(1,42)
assert s.gcd(D,U)==1

# Names and actual signed integer multiples shared with the Lean witness.
F=[-210*x**5+420*x**4-280*x**3+70*x*x-5*x,
   330*x**5-600*x**4+360*x**3-80*x*x+5*x,
   -1980*x**5+3300*x**4-1800*x**3+360*x*x-20*x]
g=[7-12*x,10*(1-x),30*(1-x)]
target=[2*(x-1)*U,U,U]
factors=[1,1,x-1]
for i in range(3):
    assert F[i].subs(x,0)==0
    assert s.rem(factors[i]*F[i]-target[i], D, x)==0
    assert s.rem(60*J(F[i])-g[i]*F[i],D,x)==0

Fin=2310*x**5-6300*x**4+5600*x**3-1850*x*x+175*x
v=(x-1)*(12*x-7)
assert Fin.subs(x,0)==0
assert s.rem(Fin-22*U*v,D,x)==0
assert s.rem(42*J(FT)-(x-1)*U,D,x)==0
assert s.rem(48*J(Fin)-14700*J(FT)+(12*x-7)*Fin,D,x)==0
inv=s.invert(U,D,x)
assert s.rem(J(FT)*inv-(x-1)/42,D,x)==0
assert s.rem(J(Fin/22)*inv-R(1225,88)*(x-1)/42+3*(x-1)*(x-b)**2,D,x)==0
print("three exact anchored ratios; D(7/12)=1811/20736; J[XD](1)=1/42")
print("terminal-grade-seven alias reduction gives the head cubic −3(X−1)(X−7/12)^2")

if "--lean-data" in sys.argv:
    def coeffs(f):
        p=s.Poly(f,x)
        if p.is_zero: return []
        assert all(c.q==1 for c in p.all_coeffs()), p
        return [int(p.nth(i)) for i in range(p.degree()+1)]
    for name,f in [('D',D),('U',U),('FT',FT),('Fin',Fin)]:
        print(f'def {name} : Poly := {coeffs(f)}')
    for i in range(3):
        a0=(factors[i]*F[i]-target[i]).expand()
        a1=(60*J(F[i])-g[i]*F[i]).expand()
        print(f'def f{i} : Poly := {coeffs(F[i])}')
        print(f'def q{i} : Poly := {coeffs(s.div(a0,D,x)[0])}')
        print(f'def r{i} : Poly := {coeffs(s.div(a1,D,x)[0])}')
    for name,p in [('qFin',Fin-22*U*v),('qJFT',42*J(FT)-(x-1)*U),
                   ('qLast',48*J(Fin)-14700*J(FT)+(12*x-7)*Fin)]:
        print(f'def {name} : Poly := {coeffs(s.div(p,D,x)[0])}')
