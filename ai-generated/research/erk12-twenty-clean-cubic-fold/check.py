"""Exact necessary quadrature obstruction for a three-way clean reverse donor fold."""
from itertools import combinations
from sympy import Matrix, Poly, QQ, Rational as Q, expand, factor, gcd, symbols

Y,q,e,f=symbols('Y q e f')
F=(Y-q)*(Y-3*q/4)*(Y**2-6*q*Y/5+3*q**2/10)
I=lambda p: Poly(p,Y).integrate().as_expr()
at=lambda p,z: p.subs(Y,z)
Int=lambda p: at(I(p),1)-at(I(p),0)
J=Y*(Y-e)*(Y-f)
z0=at(I(J),q)/q**2
z1=at(I(Y*J),q)/q**3
M=Matrix([[-q/3,Q(1,2)],[-q/4,Q(1,3)]])
v=M.inv()*Matrix([-q**2/4,-q**2/5])
assert tuple(map(factor,v))==(6*q/5,3*q**2/10)
assert expand(z0-q*q/4+(e+f)*q/3-e*f/2)==0
assert expand(z1-q*q/5+(e+f)*q/4-e*f/3)==0
J0=Y*(Y**2-6*q*Y/5+3*q*q/10)
assert expand(I((Y-q)*J0)-Y**2*(Y-q)**2*(4*Y-3*q)/20)==0
A=Matrix([[Int(Y*(1-Y)*F*Y**(k+j)) for j in (0,1,2)]for k in range(4)])
minors=[Poly(A.extract(Ix,[0,1,2]).det(method='domain-ge'),q,domain=QQ)
        for Ix in combinations(range(4),3)]
g=minors[0]
for G in minors[1:]:
    g=gcd(g,G)
assert g.monic()==Poly(1,q,domain=QQ)
print('four monic quadrature minors degrees:',[G.degree() for G in minors])
print('exact gcd of four quadrature minors:',g.monic().as_expr())
