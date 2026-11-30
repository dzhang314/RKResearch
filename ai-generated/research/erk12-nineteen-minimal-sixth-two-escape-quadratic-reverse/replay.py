"""Exact final quadratic quiet gate: upper Jacobi division and y=1 fixed split."""
from itertools import combinations
from math import prod
import sympy as s

X,y,x,u,v=s.symbols("X y x u v")
R=s.Rational
p5=lambda z:462*z**5-1260*z**4+1260*z**3-560*z*z+105*z-6
p6=lambda z:1716*z**6-5544*z**5+6930*z**4-4200*z**3+1260*z*z-168*z+7
assert s.gcd(p5(X),p6(X))==1 and p5(1)==p6(1)==1
G=X**2-(1+y)*X+(1+4*y+y*y)/6
for i in (0,1):
    assert s.expand(s.integrate(X**i*G,(X,y,1)))==0
T,rem=s.div(p5(y)*p6(X)-p6(y)*p5(X),X-y,X)
assert rem==0
_,rem=s.div(T,G,X)
A,B=[s.Poly(z,y).clear_denoms()[1].primitive()[1] for z in s.Poly(rem,X).all_coeffs()]
assert (A.degree(),B.degree())==(9,10)
assert s.gcd(A,B).degree()==0
p=13
Af,Bf=[s.Poly(F,y,modulus=p) for F in (A,B)]
assert (Af.degree(),Bf.degree())==(9,10)
assert [int(z)%p for z in Af.all_coeffs()]==[7,0,5,10,5,6,7,9,5,6]
assert [int(z)%p for z in Bf.all_coeffs()]==[8,6,6,9,1,7,0,8,2,6,2]
U=s.Poly(sum(c*y**i for i,c in enumerate([3,3,8,9,8,9,0,3,12])),y,modulus=p)
V=s.Poly(sum(c*y**i for i,c in enumerate([11,9,8,8,12,7,2,9])),y,modulus=p)
assert U*Af+V*Bf==s.Poly(1,y,modulus=p)
assert Af.resultant(Bf)%p==9

E,rem=s.div(p6(X)-p5(X),X-1,X)
assert rem==0 and E.subs(X,1)==13 and s.degree(E,X)==5
p=43
xs=[2,9,22,35,42]
assert len(set(xs))==5 and s.Poly(E,X).LC()%p and all(z not in (0,1) and E.subs(X,z)%p==0 for z in xs)
def L(z,u,v,j):
    return (pow(z,j+3,p)*pow(j+3,-1,p)-(u+v)*pow(z,j+2,p)*pow(j+2,-1,p)+u*v*pow(z,j+1,p)*pow(j+1,-1,p))%p
gates=[(L(z,u,v,1)*L(z,u,v,3)-L(z,u,v,2)**2)%p for z in xs for u,v in combinations([a for a in xs if a!=z],2)]
assert len(gates)==30 and prod(gates)%p==20
print("upper quadratic quotient: degrees 9/10 preserved, resultant 9 mod 13; y=1 split determinant product 20 mod 43")
