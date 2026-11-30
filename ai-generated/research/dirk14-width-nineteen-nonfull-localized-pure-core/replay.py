#!/usr/bin/env python3
from fractions import Fraction as Q
from math import comb
def I(p,k=0): return sum(Q(v,i+k+1) for i,v in enumerate(p))
def changed(p,a): return [(-a*p[i] if i<len(p) else 0)+(p[i-1] if i else 0)
                           for i in range(len(p)+1)]
def jacobi_x(n):
    # Rodrigues: derivative of x^(n+1) (x-1)^n, divided by x.
    from math import factorial
    return [Q((-1)**(n-j)*comb(n,j)*factorial(n+1+j),factorial(1+j))
            for j in range(n+1)]
for n in (6,7):
    S=[0]+jacobi_x(n)
    assert all(I(S,k)==0 for k in range(6))
for p in ([2,3,-1,4],[0,11,0,-8,2],[0],[1]*12):
    for a in (Q(-2),Q(3,7),Q(5)):
        for k in range(6): assert I(changed(p,a),k)==I(p,k+1)-a*I(p,k)
for z in (1,2,3):
    r=5-z
    assert [8+z+(r+j-6) for j in range(8,13)]==list(range(15,20))
    assert r+4 < r+5
assert [(f4,f5) for f4 in range(2,4) for f5 in range(f4+1,5) if f4!=3]==[(2,3),(2,4)]
print('Jacobi orthogonality, exact local recurrence, E8..E12 ranks and grade-five cells OK')
