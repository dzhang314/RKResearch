#!/usr/bin/env python3
"""Exact local examples of both four-class geometries, not RK witnesses."""
from fractions import Fraction as F
from itertools import combinations

def product(xs):
    out=F(1)
    for x in xs:out*=x
    return out

def pair(x,y):
    return sum((a*b for a,b in zip(x,y)), F(0))

def lagrange(nodes,i,x):
    a=nodes[i]
    return product((x-b)/(a-b) for j,b in enumerate(nodes) if i!=j)

def rank(rows):
    rows=[list(map(F,row)) for row in rows]
    k=0
    for j in range(len(rows[0])):
        s=next((i for i in range(k,len(rows)) if rows[i][j]),None)
        if s is None:continue
        rows[k],rows[s]=rows[s],rows[k]
        p=rows[k][j]
        for i in range(k+1,len(rows)):
            q=rows[i][j]/p
            rows[i]=[x-q*y for x,y in zip(rows[i],rows[k])]
        k+=1
        if k==len(rows):break
    return k

def check(v,z,b,P,kappa,B0,BP):
    alpha=pair(v,z)/pair(z,z)
    w=[a-alpha*u for a,u in zip(v,z)]
    assert not pair(w,z) and any(a*u for a,u in zip(w,z))
    assert [a*(a-P) for a in v]==[kappa*u for u in z]
    assert pair(b,z)==pair(b,[u*u for u in z])==pair(b,[u*a for u,a in zip(z,v)])==0
    for j in range(5):
        assert pair(b,[a**j for a in v])==B0*F(0)**j+BP*P**j
    rows=[[1,a,u] for a,u in zip(v,z)]
    genuine9=[u*a for u,a in zip(z,v)]
    assert rank(rows)==3 and rank([r+[s] for r,s in zip(rows,genuine9)])==4
    prefix=rows[:2]
    assert rank(prefix)==2 and rank(rows[:3])==3
    # Both active local covectors first occur in this third prefix.
    for t in ([1,0,0],[1,P,0]):
        assert rank(prefix+[t])==3 and rank(rows[:3]+[t])==3
    # Exact E10 full interpolation: all four literal class indicators.
    for inds in combinations(range(4),3):
        assert rank([rows[i]+[genuine9[i]] for i in inds])==3
    print(f"kappa={kappa}: four local classes, moments 0..4, both simultaneous carriers at prefix three; b={b}.")

P=F(2)
B0=F(1)
v=list(map(F,[-2,1,-1,3]))
z=[a*(a-P) for a in v]
BP=-product(-a for a in v)/product(P-a for a in v)
assert all(a not in (F(0),P) for a in v)
b=[B0*lagrange(v,i,F(0))+BP*lagrange(v,i,P) for i in range(4)]
check(v,z,b,P,F(1),B0,BP)

v=[F(0),P,F(0),P]
z=list(map(F,[-2,3,1,2]))
BP=-B0*z[0]*z[2]/(z[1]*z[3])
b=[F(0)]*4
for side,mass in (([0,2],B0),([1,3],BP)):
    nodes=[z[i] for i in side]
    for j,i in enumerate(side):b[i]=mass*lagrange(nodes,j,F(0))
check(v,z,b,P,F(0),B0,BP)
print("Independent Fraction witnesses verify the local trace arithmetic only.")
