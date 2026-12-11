import sympy as s
from math import factorial as F
B=s.Matrix([[s.Rational(F(i)*F(j),F(i+j+2)) for j in range(1,6)]for i in range(1,6)])
D=s.diag(2,3,4,5,6)
B0=s.Matrix([[s.Rational(F(i)*F(j),F(i+j+1)) for j in range(1,6)]for i in range(1,6)])
BC=s.Matrix([[s.Rational(F(i)*F(j+1),F(i+j+2)) for j in range(1,6)]for i in range(1,6)])
assert BC==B*D and B0==D*B+B*D and B.det()!=0
T=B.inv()*D*B
assert T==s.Matrix([[38,2,0,0,0],[-360,-3,3,0,0],[1200,0,-4,4,0],[-1650,0,0,-5,5],[792,0,0,0,-6]])
print('anchored ordinary, clock, advance pairing identities and sparse T columns2..5 checked')
a,p=s.symbols('a p')
M=s.Matrix([[j*a**(j-1),a**(j-1),j*p**(j-1),p**(j-1)] for j in range(2,6)])
print('repeat confluent determinant',s.factor(M.det()))
assert s.factor(M.det()-a**3*p**3*(a-p)**4)==0
x,g,r=s.symbols('x gamma rho')
lf=[1-r]+[j*p**(j-1) for j in range(2,6)]
eq=[s.expand((j+1-g)*lf[j-1]-x*j*lf[j-2])for j in range(2,6)]
assert s.simplify(eq[2]/(4*p*p*p)-eq[1]/(3*p*p) - (1-x/p))==0
assert s.expand(eq[1].subs({x:p,g:2}))==0
assert s.expand(eq[0].subs({x:p,g:2})-2*p*r)==0
print('fresh recurrence j3,j4 forces x=p gamma=2; j2 gives 2p rho=0')
