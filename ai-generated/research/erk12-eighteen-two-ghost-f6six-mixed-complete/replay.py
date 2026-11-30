from fractions import Fraction as Q

basis = [[1], [-2,3], [3,-12,10]]
gram = [[sum(Q(a*b, i+j+2) for i,a in enumerate(p) for j,b in enumerate(q))
         for q in basis] for p in basis]
assert gram == [[Q(1,2),0,0],[0,Q(1,4),0],[0,0,Q(1,6)]]
print("Exact positive quadratic Gram for X dX: scaled norms 1/2, 1/4, 1/6.")
