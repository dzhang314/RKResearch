"""Exact Jacobi normalization and two fixed source primitive gates."""
from sympy import Rational as Q, expand, factor, gcd, integrate, symbols
from math import prod
X,T,r=symbols('X T r')
J=lambda x:-1+20*x-120*x**2+300*x**3-330*x**4+132*x**5
assert expand(J(1-X)+J(X))==0 and J(1)==1 and J(0)==-1
assert all(integrate(T*(1-T)*J(T)*T**j,(T,0,1))==0 for j in range(5))
print("Exact five positive-Jacobi orthogonality moments and endpoint/reflection normalization")
x=[Q(1,2),Q(3,4),Q(1)]
m=[Q(1),Q(27,8),Q(-28)]
M=prod(X-a for a in x)
s=[a/(b*prod(a-c for j,c in enumerate(x)if i!=j))for i,(a,b)in enumerate(zip(x,m))]
Xi=sum(a*J(1-y)for a,y in zip(s,x))
assert Xi==Q(95,504)
F=[]
for j,L in zip((1,2),(-Q(3,112),-Q(3,448))):
    h=X**j*M
    assert all(h.subs(X,a)==0 for a in x)
    I=integrate(h,(X,0,r))
    k=sum(a*I.subs(r,n)/n for a,n in zip(s,x))
    assert k==L
    u=factor(r*J(1-r)*L-I*Xi)
    F.append(u)
    print("exact original source terminal probe",j,u)
assert gcd(*F)==r
assert [v.subs(r,Q(2,3)) for v in F]==[Q(1459,489888),Q(2879,4408992)]
print("gcd r; guarded r!=0 impossible. Both true terminal reads also separated at literal r=2/3")
