from itertools import combinations
from sympy import symbols, jacobi, Poly, expand, integrate, factor, resultant, Rational as Q
T=X=symbols("X")
J=lambda n:Poly(jacobi(n,1,1,2*T-1),T).monic().as_expr()
for n in range(4,9):
    for j in range(n):
        assert integrate(T*(1-T)*J(n)*T**j,(T,0,1))==0
b=integrate(T*(1-T)*J(6)**2,(T,0,1))/integrate(T*(1-T)*J(5)**2,(T,0,1))
assert expand((T-Q(1,2))*J(6)-b*J(5)-J(7))==0
assert Poly(J(6),T).gcd(Poly(J(5),T)).degree()==0
z,w,x=symbols("z w x")
P=3*x*x-5*(z+w)*x+10*z*w
M=(z*z-z*w+w*w)*x*x-3*z*w*(z+w)*x+6*z*z*w*w
assert factor(resultant(P,M,x))==4*w*w*z*z*(5*w*w-14*w*z+5*z*z)**2
assert expand(25*(z+w)**2-120*z*w-5*(5*w*w-14*w*z+5*z*z))==0
print("Exact Jacobi recurrence, scalar degree budgets, and guarded first-pure resultant.")
