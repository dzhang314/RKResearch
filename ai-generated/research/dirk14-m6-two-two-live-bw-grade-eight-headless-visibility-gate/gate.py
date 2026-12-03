#!/usr/bin/env python3
"""Exact small checks for the two measured F8 terms and cubic fit."""
from fractions import Fraction as F
from itertools import permutations
import sys
assert sys.argv[1:] in ([],["fast"],["direct"])
direct=sys.argv[1:]==["direct"]
def dot(x,y): return sum(a*b for a,b in zip(x,y))
def mul(a,b):
    c=[F(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): c[i+j]+=x*y
    return c
def at(p,x):
    out=F(0)
    for c in reversed(p): out=out*x+c
    return out
def coeff(p,k): return p[k] if k<len(p) else 0
def solve(a,b):
    n=len(b)
    mat=[list(map(F,row))+[F(x)] for row,x in zip(a,b)]
    for j in range(n):
        i=next(i for i in range(j,n) if mat[i][j])
        mat[i],mat[j]=mat[j],mat[i]
        p=mat[j][j]
        mat[j]=[x/p for x in mat[j]]
        for i in range(n):
            if i!=j:
                r=mat[i][j]
                mat[i]=[a-r*b for a,b in zip(mat[i],mat[j])]
    return [a[-1] for a in mat]

n=0
for a,*S in permutations(map(F,[-3,-1,1,4])):
    kap=F(5,7)*(a+1)+F(2,3)
    if direct:
        p=solve([[x**j for j in range(4)] for x in [a]+S],[kap,0,0,0])
    else:
        p=[kap]
        for s in S:
            p=mul(p,[-s/(a-s),1/(a-s)])
    z=F(1)
    for s in S:
        assert a-s
        z*=a-s
    assert at(p,a)==kap and all(at(p,s)==0 for s in S)
    assert p[3]==kap/z!=0
    n+=1
assert n==24
print(f"{n} exact actual-clock cubic compensation assignments; true leading multiplier nonzero.")
