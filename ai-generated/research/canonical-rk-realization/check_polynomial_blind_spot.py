#!/usr/bin/env python3
"""Exact positive-output regression for the existing rooted-series checker."""
from fractions import Fraction as F
from math import comb, factorial
from minimal_check import Aop, dot, output, quotient, tree_data


def pair(r, m):
    rows = [{}]
    delta = {0: 1}
    for _ in range(m):
        start = len(rows)
        rows.extend({i: j*a for i,a in delta.items()} for j in range(1,r+1))
        delta = {0: (-1)**r, **{start+j-1: (-1)**(r-j)*comb(r,j)
                              for j in range(1,r+1)}}
    n = len(rows)
    eps = F(1,n*2**r)
    b = [F(1,n)]*n
    b1 = [b[i]+eps*delta.get(i,0) for i in range(n)]
    assert sum(b)==sum(b1)==1 and all(z>0 for z in b+b1)
    return rows,b,b1,eps


def step(A, b, f, t, y, h):
    slopes = []
    for row in A:
        c = sum(row.values())
        v = y+h*sum(a*slopes[j] for j,a in row.items())
        slopes.append(f(t+h*c,v))
    return y+h*dot(b,slopes)


A,b,other,eps = pair(3,2)
diff = [y-x for x,y in zip(b,other)]
Q,w,r,_ = quotient(A,diff)
assert r==len(A)==7 and w and any(w)
ts,ns,_ = tree_data(13)
witnesses = [(n,x) for n,x in zip(ns,output(A,diff,ts)) if x]
assert witnesses==[(13,1296*eps)]
for h in map(F,(1,2,3)):
    f = lambda t,y: 1 + t + (1-t)*y + (1+t*t)*y*y
    assert step(A,b,f,F(1),F(1,2),h)==step(A,other,f,F(1),F(1,2),h)
    cubic = lambda t,y: 1+y**3
    assert step(A,other,cubic,F(0),F(0),h)-step(A,b,cubic,F(0),F(0),h)==1296*eps*h**13

for r,m in [(2,3),(3,4),(4,2)]:
    A,b,other,eps = pair(r,m)
    col = (F(1),)*len(A)
    for _ in range(m):
        col=tuple(x**r for x in Aop(A,col))
    assert dot([z-y for y,z in zip(b,other)],col)==eps*factorial(r)**((r**m-1)//(r-1))

print("7 distinct stage profiles; first distinguishing tree at order 13.")
print("Positive outputs: quadratic test agrees, cubic step differs by 1296 ε h^13.")
print("Deeper full-branch witnesses agree with the exact recurrence.")
