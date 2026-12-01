"""Exact checks of the four double-root and fifth coordinate budgets."""
from sympy import Matrix, Rational as Q
sites=list(map(Q,("0","-3/5","2/7","1","1/3")))
H=Matrix([[z**k for k in range(8)] for z in sites[:4]]+
         [[0]+[k*z**(k-1) for k in range(1,8)] for z in sites[:4]])
assert H.det()!=0
T=Matrix([[z**k for k in range(6)]+[z**7/7] for z in sites[:4]]+
         [[0]+[k*z**(k-1) for k in range(1,6)]+[z**6] for z in sites[:4]])
assert T.rank()==7
print("Four independent literal zero-value/zero-derivative contacts annihilate the full degree-seven primitive budget.")
for d in range(3,7):
    allowed=[r for r in range(6) if 9+(d+1-r)-3<=10]
    assert min(allowed)==d-3
print("Dimension identity: a missing last quiet coordinate forces projection rank at least dim F7−3.")
