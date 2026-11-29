#!/usr/bin/env python3
from itertools import permutations

def det(rows):
    n=len(rows)
    out=0
    for p in permutations(range(n)):
        sign=(-1)**sum(p[i]>p[j] for i in range(n) for j in range(i+1,n))
        v=sign
        for i,j in enumerate(p): v*=rows[i][j]
        out+=v
    return out

# Row-wise x degrees <= (1,2,4,4); y degrees <= (2,3,1,4).
# The two difference polynomials have bidegrees at most (11,10).
# This integer grid certifies their exact polynomial equality.
for x in range(12):
    for y in range(11):
        k=2*x-3
        A=[[2,2*x,2,y*y],[3,3*x*x,2,y**3],
           [k,-k*k*x*x,2*(y-1),0],
           [4*k,4*k*x**3,2*k-2*(x-1)*(y-1),k*y**4]]
        assert det(A)==12*k*x*y*y*(x-1)*(y-1)*(x-y)**2
        assert det([r[:3] for r in A[1:]])==12*k*x*x*(x-1)*(x-3*y+x*y)
print("PASS: exact bidegree-sufficient augmented and coefficient minor checks")
