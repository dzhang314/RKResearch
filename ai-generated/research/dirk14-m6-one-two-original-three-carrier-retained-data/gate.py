#!/usr/bin/env python3
"""Exact two-retained-carrier and terminal three-column checks."""
from fractions import Fraction as F
from math import prod
from sys import argv
direct=len(argv)==2 and argv[1]=="direct"
assert direct or len(argv)==1


def solve(rows, targets):
    a=[list(map(F,row))+[F(y)] for row,y in zip(rows,targets)]
    for k in range(len(a)):
        h=next(i for i in range(k,len(a)) if a[i][k])
        a[k],a[h]=a[h],a[k]
        u=a[k][k]
        a[k]=[x/u for x in a[k]]
        for i in range(len(a)):
            if i!=k:
                a[i]=[x-a[i][k]*y for x,y in zip(a[i],a[k])]
    return [r[-1] for r in a]


for g,k,B3 in (([F(1),F(2),F(0)],F(7,11),F(1,9)),
    ([F(-1),F(3),F(4)],F(-2,3),F(13,5)),
    ([F(-1,2),F(4,3),F(-7,5)],F(6,47),F(-7,12))):
    if direct:
        d=solve([[t**j for t in g] for j in range(3)],[0,0,k])
    else:
        d=[k/prod(t-u for u in g if u!=t) for t in g]
    L=B3*g[2]/d[2]
    b=[L*d[i]/g[i] for i in range(2)]+[B3]
    beta=[b[i]-B3*d[i]/d[2] for i in range(2)]
    K=B3*k/d[2]
    if direct:
        assert beta==solve([[1,1],g[:2]],[K/(g[0]*g[1]),0])
    else:
        assert beta==[-K/(g[i]*(g[i]-g[1-i])) for i in range(2)]
    assert all(beta)
    assert sum(beta)==K/(g[0]*g[1])==sum(b)
    assert sum(t*y for t,y in zip(g,beta))==0
    assert sum(t*t*y for t,y in zip(g,beta))==-K
    assert sum(t*t*y for t,y in zip(g,b))==0
    assert (g[2]!=0) or b[:2]==[0,0]
print("Both retained ordinary weights are nonzero, with exact local mass and signed g-square (including original g3=0).")

for u,s,B17,B18,B19 in ((F(1),F(2),F(-1),F(3),F(7,5)),
        (F(-2,5),F(1,3),F(2,11),F(1,7),F(-3,7)),
        (F(9,5),F(3,5),F(-4,3),F(5,8),F(1,56)),
        (F(3),F(2),F(5,6),F(-7,6),F(1,56))):
    cols=[[B17,B18,B19],[B17*u,B18*s,0],[B17*u*u,B18*s*s,0]]
    targets=[B17*u,B17*u*u/2,B17*u*u*u/3]
    expected=[u*(2*u-3*s)/(6*(u-s)),
              B17*u**3/(6*B18*s*(u-s)),
              B17*u*(3*s-u)/(6*B19*s)]
    if direct:
        assert solve(cols,targets)==expected
    else:
        assert [sum(a*b for a,b in zip(r,expected)) for r in cols]==targets
    assert expected[1]!=0
print("The three literal raw17 column coefficients agree by exact original D1/D2/D3 (zero diagonals or terminal tap included).")
