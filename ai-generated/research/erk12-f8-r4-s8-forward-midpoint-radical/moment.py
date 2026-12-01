"""Exact signed moment rank at the genuine forward midpoint."""
from fractions import Fraction as F
from math import prod
import sympy as s
X=s.symbols('X');d=s.Rational(1,2)
W=X*(1-X)
q=(66*X**4-132*X**3+84*X**2-18*X+1)/66
G=(X-d)*q
integ=lambda f:s.integrate(f,(X,0,1))
assert all(integ(W*G*X**j)==0 for j in range(5))
assert G.subs(X,1)==s.Rational(1,132)
assert q.subs(X,d)==s.Rational(5,528)
assert integ(W*q)==s.Rational(2,3465)
assert integ(W*q*q)==s.Rational(1,182952)
M=s.Matrix(5,5,lambda i,j:integ(W*(X-d)*X**(i+j)))
assert M* s.Matrix([s.expand(q).coeff(X,i)for i in range(5)])==s.zeros(5,1)
assert M[:4,:4].det()==s.Rational(1,17923368960000)
assert M.rank()==4
print('exact signed midpoint P4 moment rank four, radical G5/(X−1/2)')
print('original origin multiplier G5(1) = 1/132; continuous normalized contact mass = 2/3465')
