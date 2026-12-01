"""Exact local-height subtraction and both oriented pure Lobatto moments."""
from sympy import Matrix, Rational, expand, integrate, sqrt, symbols

t, p, q, x, m, n, A, J, z = symbols("t p q x m n A J z")
assert expand(m*(J+n*A)-n*(J+m*A)-J*(m-n)) == 0
C = t*(t-1)*(t*t-p*t+q)
j0, j1 = [integrate(t**j*C,(t,0,1)) for j in [0,1]]
M = Matrix([[j0.coeff(p),j0.coeff(q)],[j1.coeff(p),j1.coeff(q)]])
assert M.det() == Rational(1,720)
assert M.inv()*Matrix([Rational(1,20),Rational(1,30)]) == Matrix([1,Rational(1,5)])
u,v = (1-sqrt(5)/5)/2,(1+sqrt(5)/5)/2
assert 0<u<v<1
assert expand(u+v)==1 and expand(u*v)==Rational(1,5)
h = t*(t*t-t+Rational(1,5))*(t-1)*(t-z)
assert expand(integrate(h,(t,0,z))+z**3*(z-1)**3/30)==0
print("Exact same-label scalar subtraction, unique normalized Lobatto endpoint, and second pure exit collision.")
