"""Small exact algebraic checks used by the genuine old-trace split."""
from sympy import Matrix, expand, symbols
a,b,u,c=symbols('a b u c')
assert expand(Matrix([[a,u*a],[b,b]]).det()-a*b*(1-u))==0
r=[c]
for i in range(3):r.append(expand(u*r[-1]))
assert r==[c,c*u,c*u**2,c*u**3]
print('one live early pure-old line must be a coordinate, and the other trace is scaled evaluation')
