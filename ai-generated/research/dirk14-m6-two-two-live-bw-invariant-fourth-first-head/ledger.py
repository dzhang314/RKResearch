#!/usr/bin/env python3
"""Independent exact checks for the first invariant-fourth head formulas."""
from fractions import Fraction as Q
from itertools import permutations,product
from sys import argv
assert len(argv)==2 and argv[1] in ("fast","direct")
direct=argv[1]=="direct"
X=tuple(map(Q,(-3,-1,1,2,4)))

def solve(A,b):
    a=[row+[c] for row,c in zip(A,b)]
    n=len(a)
    for j in range(n):
        i=next(i for i in range(j,n) if a[i][j])
        a[j],a[i]=a[i],a[j]
        p=a[j][j]
        a[j]=[x/p for x in a[j]]
        for i in range(n):
            if i!=j:
                x=a[i][j]
                a[i]=[c-x*y for c,y in zip(a[i],a[j])]
    return [row[-1] for row in a]

count=0
for s,t,x in permutations(X,3):
    clocks=(s,t,x)
    fit=lambda r,k: x**3*(2*k-x)/(12*r*(r-k)*(r-x))
    head_formula_s,head_formula_t=fit(s,t),fit(t,s)
    if direct:
        weights=solve([[r**j for r in clocks] for j in (1,2,3)],
                      [x**(j+1)/(j+1) for j in (1,2,3)])
    else:
        weights=[]
        for r in clocks:
            a,b=[z for z in clocks if z!=r]
            weights.append((x**4/4-(a+b)*x**3/3+a*b*x**2/2)/(r*(r-a)*(r-b)))
    actual=sum(w*r**4 for w,r in zip(weights,clocks))-x**5/5
    expected=x**3*(x*x/20-(s+t)*x/12+s*t/6)
    assert (weights[0],weights[1])==(head_formula_s,head_formula_t)
    assert all(sum(w*r**j for w,r in zip(weights,clocks))==x**(j+1)/(j+1) for j in (1,2,3))
    assert actual==expected
    count+=1
print("Distinct three-clock first-head real row formulas",count)
for x in X:
    y=x/2
    if direct:
        weight=solve([[y,x],[y*y,x*x]],[x*x/2,x**3/3])
    else:
        weight=[2*x/3,x/6]
    assert weight==[2*x/3,x/6]
    err=weight[0]*y**4+weight[1]*x**4-x**5/5
    assert err==x**5/120 and err/weight[0]==x**4/80
    s,t=x,y
    assert err==x**3*(x*x/20-(s+t)*x/12+s*t/6)
print("True Simpson aggregate and exceptional repeated-clock moment",len(X))
