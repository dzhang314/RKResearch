"""Exact regular adjacent-moment identity and independent cardinal arithmetic."""
from sympy import Matrix, Poly, Rational, cancel, expand, factor, integrate, symbols
j,c,w,z,k,l=symbols('j c w z k l')
m0,m1,m2=symbols('m0 m1 m2')
G0=j*(k*m0+l*m1)
G1=(j+1)*(k*m1+l*m2)
U=(j+1-c)*((j+1)*k-z*k*(j-c)/w-z*j*l-1)+l*(j+1)**2*w
v=(G1-z*G0-m1).subs({m0:(j-c)*m1/(j*w),m2:(j+1)*w*m1/(j+1-c)})
assert cancel((j+1-c)*v-m1*U)==0
assert Poly(U,j).degree()==2 and expand(U.subs(j,c-1))==c*c*l*w
assert cancel(Poly(cancel(U.subs(l,0)/(j+1-c)),j).nth(1)-k*(w-z)/w)==0
assert Matrix([[x**a for a in range(3)]for x in (2,3,4)]).det()==2
T=symbols('T')
assert [integrate(T*(T-1)*T**i,(T,0,1))for i in (1,2)]==[-Rational(1,12),-Rational(1,20)]
print('true first-4/5/6 matched-envelope adjacent moment quadratic and both exact cardinal moments')
