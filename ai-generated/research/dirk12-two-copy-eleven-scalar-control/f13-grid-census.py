#!/usr/bin/env python3
"""All anchored scalar supports through eleven sites and admissible six-site offsets in F13."""
from itertools import combinations
from math import comb
p=13
def poly(X):
    r=[1]
    for a in X:r=[(u-a*v)%p for u,v in zip([0]+r,r+[0],strict=True)]
    return r
m=[pow(j+1,-1,p) for j in range(12)]
s=[-sum((-1)**j*comb(3,j)*pow(i+j+2,-1,p) for j in range(4))*pow(6,-1,p)%p for i in range(8)]
def valid(nodes,moments):
    q=poly(nodes)
    return all(not sum(u*v for u,v in zip(q,moments[j:]))%p for j in range(len(moments)-len(nodes)))
grids=[];offsets=[]
for k in range(10):
    for A in combinations(range(2,p),k):
        X=(0,1,*A)
        if not valid(X,m):continue
        grids.append(X)
        for C in combinations(A,min(len(A),6)):
            if valid(C,s):offsets.append((X,C))
assert len(grids)==5 and set(map(len,grids))=={11}
assert offsets == [
 ((0,1,2,3,4,5,7,9,10,11,12),(3,4,5,7,9,12)),
 ((0,1,3,4,5,6,7,8,9,10,11),(3,5,7,8,10,11))]
print('Five anchored scalar supports survive; no support has fewer than eleven sites.')
for X,C in offsets:
    print('scalar=',X,'six-body=',C,'proper heads=',tuple(x for x in X if x not in (0,1,*C)))
