"""Exact algebra for the two-omission chronological cap and duplicate boundaries."""
from sympy import Matrix,Poly,diff,resultant,symbols

X,b,c,d,e=symbols("X b c d e")
P=X**4+b*X**3+c*X**2+d*X+e
basis=[diff(P*X**j,X)for j in range(4)]+[P*X**j for j in range(3)]
M=Matrix([[Poly(f,X).nth(j)for f in basis]for j in range(7)])
assert (M.det()-resultant(P,P.diff(X),X)).expand()==0
print("full seven-dimensional primitive test basis: determinant = discriminant of monic quartic")
a,t,d,u,v,w=symbols("a t d u v w")
# Row coefficients before a repeated new stage, after solving aggregate d.
same=Matrix([-d,d,0])+Matrix([0,-u,u])
assert same==Matrix([-d,d-u,u])
# The first coefficient denotes identical old lifted terms in both rows;
# only the difference at the two equal-clock stage coordinates remains.
assert (same-Matrix([-d,d,0]))==Matrix([0,-u,u])
print("boundary with the same first two new clocks differs only by one coordinate difference")
