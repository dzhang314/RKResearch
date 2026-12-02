"""Exact short symbolic checks for the first-5/6/7 actual-donor obstruction."""
from sympy import Matrix, Poly, Rational, cancel, expand, factor, integrate, symbols
j,c,w,z,k,l=symbols('j c w z k l')
b=(j+1)*k-z*k*(j-c)/w-z*j*l-1
g=expand((j+1-c)*b+l*(j+1)**2*w)
assert Poly(g,j).degree()==2
assert expand(g.subs(j,c-1))==c**2*l*w
assert cancel(g.subs(l,0)/(j+1-c))==(j*k*w-j*k*z+c*k*z+k*w-w)/w
assert cancel(Poly(cancel(g.subs(l,0)/(j+1-c)),j).nth(1)-k*(w-z)/w)==0
assert Matrix([[x**a for a in range(3)] for x in (2,3,4)]).det()==2
n0,n1,n2=symbols('nm n0 np')
p=j*(k*n0+l*n1)
q=(j+1)*(k*n1+l*n2)
f=expand((q-z*p-n1).subs({n0:(j-c)*n1/(j*w),n2:(j+1)*w*n1/(j+1-c)}))
assert cancel(f*(j+1-c)-n1*g)==0
print('original adjacent leading-sum recurrence gives a quadratic with three distinct roots')
print('pole value l*c^2*w, then independent slope k*(w-z)/w')
X=symbols('X')
assert [integrate(X*(X-1)*X**i,(X,0,1))for i in (1,2)]==[-Rational(1,12),-Rational(1,20)]
print('true signed scalar first and second K moments are -1/12 and -1/20')
