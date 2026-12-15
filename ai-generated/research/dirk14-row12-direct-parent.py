"""Exact tapped order-four replay of the direct-parent grade debit.

This checks the chronology and the rooted multiplication rule,
not the order-fourteen rank hypotheses.
"""
from fractions import Fraction as F
from functools import lru_cache
from math import prod
from itertools import combinations_with_replacement

# Classical RK4, with a dead second origin copy. The third stage uses
# the copy instead of the literal origin. The grade-two pure defect
# starts at the first receiver, not at the dead stage.
A=tuple(tuple(F(x,2) for x in row) for row in
        [[0,0,0,0,0],[0,0,0,0,0],[0,1,0,0,0],[0,0,1,0,0],[0,0,0,2,0]])
b=tuple(F(i,6) for i in (1,0,2,2,1))
c=tuple(map(sum,A))
p=tuple(sum(x*y for x,y in zip(row,c))-ci**2/2 for row,ci in zip(A,c))
assert p==(0,0,F(-1,8),F(1,8),0)
v=(0,-1,1,0,0)
alpha=A[2][1]/p[2]
Ap=tuple(tuple(x+alpha*u*y for x,y in zip(row,v)) for row,u in zip(A,p))
assert tuple(map(sum,Ap))==c
assert not any(Ap[i][k] for i in range(5) for k in range(i+1,5))
assert A[2][1] and not Ap[2][1] and Ap[3][1]
assert sum(w*u for w,u in zip(b,p))==0
@lru_cache(None)
def size(t):return 1+sum(map(size,t))
@lru_cache(None)
def phi(M,t):
    return tuple(prod(sum(x*y for x,y in zip(row,phi(M,s))) for s in t) for row in M)
def output(M,t):return sum(x*y for x,y in zip(b,phi(M,t)))
def treefact(t):return size(t)*prod(map(treefact,t))
trees=[[()]]
for n in range(2,6):
    T=sum(trees,[])
    trees.append([t for k in range(1,n) for t in combinations_with_replacement(T,k) if size(t)==n])
assert [len(T) for T in trees]==[1,1,2,4,9]
assert all(output(M,t)==F(1,treefact(t)) for M in (A,Ap) for T in trees[:4] for t in T)
diff=sum(output(A,t)!=output(Ap,t) for t in trees[-1])
assert diff>0
print('PASS: dead tap pushed from 3 to 4, all eight order≤4 rooted outputs exact,',diff,'grade-4 changes')
