"""Exact coefficient checks for the local monomial exclusions."""
from sympy import symbols,Rational as Q,integrate,expand
x,t,e,f0,f1,r0,c1,c2,c3,c4,q0,q1,q2=symbols("x t e f0 f1 r0 c1 c2 c3 c4 q0 q1 q2")
J=lambda p:integrate(p.subs(x,t),(t,0,x))
C=x**4+c3*x**3+c2*x*x+c1*x
q=q0+q1*x
R=r0+x/5
def coefficient(b,i):return expand(b).coeff(x,i)
d1=J(C)+e*x*q-C*R
assert coefficient(d1,4)==c3/20-r0
assert coefficient(d1,3)==Q(2,15)*c2-r0*c3
der=(x**3+20*r0*x*x+150*r0**2*x+c1).diff(x)
assert expand(der-(3*(x+20*r0/3)**2+Q(50,3)*r0*r0))==0
d3=J(C)+e*x**3*q-C*R
assert coefficient(d3,1)==-r0*c1
assert coefficient(d3,2)==3*c1/10-r0*c2
d2=J(C)+e*x*x*q-C*R
assert coefficient(d2,1)==-r0*c1
assert coefficient(d2,4)==c3/20-r0
Cs=x**5+c4*x**4+c3*x**3+c2*x*x+c1*x
ds2=J(Cs)+e*x*x*(q+q2*x*x)-Cs*(r0+x/6)
assert coefficient(ds2,1)==-r0*c1
assert coefficient(ds2,5)==c4/30-r0
print("Exact low coefficient exclusion of d=1, d=3 and the four-contact d=2 monomial.")
H=e*(x**4-C);F=f0+f1*x
assert coefficient(J(H)+H*F,1)==-e*c1*f0
print("Exact simple-origin coefficient for the separated fourth update: k=−ηF(0).")
