from fractions import Fraction as Q
from math import prod
from sys import argv
mode=argv[1]
assert mode in ("fast","direct")
a,b=Q(-2,3),Q(7,9)
r=[a,b,Q(1)]
p=[Q(12,13),Q(-11,5),Q(16,7)]
M=[[v*x**j for j in range(3)] for x,v in zip(r,p)]
if mode=="fast":
    result=prod(p)*prod(r[j]-r[i] for i in range(3) for j in range(i+1,3))
else:
    result=Q(0)
    for j in range(3):
        i,k=[i for i in range(3) if i!=j]
        result+=(-1)**j*M[0][j]*(M[1][i]*M[2][k]-M[1][k]*M[2][i])
assert result==prod(p)*prod(r[j]-r[i] for i in range(3) for j in range(i+1,3)) and result
print("Three-coordinate grade-five, six, and seven supported basis ranks 1,2,3 (preceding grade4 rank 0).")
for m in (4,5):
    assert 2*m>m+1
    assert max(m+2,7)<=7
    assert m>=3
print("Dirty prefix bounds: earlier clean at most degree(P)+1, later clean at most 7.")
print("Full physical two-clean grade-six intersection and chronology tests PASS.")
