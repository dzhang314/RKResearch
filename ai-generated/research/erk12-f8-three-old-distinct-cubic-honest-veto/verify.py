"""Checks for nine-site cutoffs and the extra nodal degree at the rational seed."""
from fractions import Fraction as Q
from math import prod
from sympy import Matrix, Rational, Symbol, expand, integrate
from itertools import combinations
for j in range(2,6):
    m=9-j
    A=Matrix([[int(a+b==8)for a in range(9)]for b in range(m+1)])
    assert A.rank()==10-j and all(not x for x in A[:,:j-1])
T=Symbol('T')
K=T*(T-1)
ys=[Q(1,2),Q(81,125),Q(783,1000),Q(33,1000),Q(27,250),Q(223,250),
    Q(2,9),Q(1,3),Q(7888097317448,8446250829067)]
E=prod(T-Rational(a.numerator,a.denominator)for a in ys)
assert integrate(expand(K*E),(T,0,1))==0
ys=[Rational(v.numerator,v.denominator)for v in ys]
b=[]
for i,yi in enumerate(ys):
    rest=prod(T-z for j,z in enumerate(ys)if j!=i)
    g=integrate(expand(K*rest),(T,0,1))
    b.append(g/rest.subs(T,yi))
for n in range(10):
    assert sum(w*t**n for w,t in zip(b,ys))==-Rational(1,(n+2)*(n+3))
J=-1+20*T-120*T**2+300*T**3-330*T**4+132*T**5
assert all(integrate(T*(1-T)*J*T**i,(T,0,1))==0 for i in range(5))
assert J.subs(T,0)==-1 and J.subs(T,1)==1
print('nine-site leading pairing gives all forced j−2 dimensions; exact nodal and all ten K moments through degree nine at rational no-twin seed')
print('same terminal Jacobi5 normalization and actual j=1..5 moments')
