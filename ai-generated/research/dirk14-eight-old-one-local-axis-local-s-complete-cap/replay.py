"""Check the exact pure Lobatto exit and its first unattainable successor."""
from sympy import Matrix, Rational as Q, expand, integrate, symbols

t, p, r, y = symbols("t p r y")
h = t*(t-1)*(t*t-p*t+r)
j0, j1 = [integrate(t**k*h, (t, 0, 1)) for k in range(2)]
assert j0 == p/12-r/6-Q(1,20)
assert j1 == p/20-r/12-Q(1,30)
M = Matrix([[j0.coeff(p), j0.coeff(r)], [j1.coeff(p), j1.coeff(r)]])
assert M.det() == Q(1,720)
assert M.inv()*Matrix([Q(1,20), Q(1,30)]) == Matrix([1,Q(1,5)])
next_hull = t*(t*t-t+Q(1,5))*(t-1)*(t-y)
assert expand(integrate(next_hull, (t, 0, y)) + y**3*(y-1)**3/30) == 0
print("Exact original P5 conditions force the first pure Lobatto exit and rule out every different second pure clock.")
