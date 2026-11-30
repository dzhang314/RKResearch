#!/usr/bin/env python3
"""The pinned unrestricted floor and an exact tail restriction test."""
from fractions import Fraction as F
from functools import lru_cache
from hashlib import sha256
from os import environ
from pathlib import Path

here=Path(__file__).resolve().parent
repo=Path(environ.get("RK_M5_REPO",here.parents[2]))
for line in (here/"FLOOR.tsv").read_text().splitlines()[1:]:
    path,digest=line.split("\t")
    assert sha256((repo/path).read_bytes()).hexdigest()==digest,path
print("Unrestricted characteristic-zero order-14 stage floor: pinned source verified.")

A=[[F(x) for x in row] for row in
   [[0,0,0,0,0],["1/4","1/4",0,0,0],[0,0,1,0,0],
    [0,0,"1/2",0,0],["1/2","1/2",0,0,0]]]
b=list(map(F,["1/4","1/2",0,0,"1/4"]))
keep=[0,1,4]
A2=[[A[i][j] for j in keep] for i in keep]; b2=[b[i] for i in keep]
c=[sum(row,F(0)) for row in A]
assert c[2]==1 and c[3]==c[1] and all(c[j]!=0 or j==0 for j in range(5))
assert all(sum(A[i][j]*b[i] for i in range(5))==(1-c[j])*b[j] for j in range(5))
@lru_cache(None)
def size(t):return 1+sum(size(u) for u in t)
@lru_cache(None)
def trees(n):
    if n==1:return ((),)
    choices=tuple(t for k in range(1,n) for t in trees(k))
    def forests(left,start):
        if left==0:
            yield ();return
        for j in range(start,len(choices)):
            t=choices[j]
            if size(t)<=left:
                for u in forests(left-size(t),j):yield (t,)+u
    return tuple(forests(n-1,0))
def calc(A):
    @lru_cache(None)
    def stage(t):
        z=[F(1)]*len(A)
        for u in t:
            y=stage(u)
            z=[v*sum(a*b for a,b in zip(row,y)) for v,row in zip(z,A)]
        return z
    return stage
S,T=calc(A),calc(A2)
count=0
for n in range(1,9):
    for t in trees(n):
        assert len(S(t))==5 and [S(t)[i] for i in keep]==T(t)
        assert sum(x*y for x,y in zip(S(t),b))==sum(x*y for x,y in zip(T(t),b2))
        count+=1
assert count==200,count
print(f"{count} exact rooted columns and ordinary outputs agree in the tail-restriction example.")
