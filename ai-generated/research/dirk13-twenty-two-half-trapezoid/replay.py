#!/usr/bin/env python3
"""Exact integer replay of the shared-origin half-endpoint trapezoid method."""
from fractions import Fraction as F
from functools import cache
from math import factorial, lcm, prod
import json
from pathlib import Path
import sys

def tableau(r=6):
    widths=range(r+1)
    steps=[F(2,2*m+1) for m in widths]
    nodes=[h*h for h in steps]
    lam=[prod(-w/(v-w) for w in nodes if v!=w) for v in nodes]
    A=[[]]
    b=[sum(w*h/2 for w,h in zip(lam,steps))]
    for m in range(1,r+1):
        start=len(A)
        h=steps[m]
        for j in range(m):
            A.append([h/2]+[F(0)]*(start-1)+[h]*j+[h/2])
            b.append(lam[m]*h)
    return A,b

@cache
def leaves(t):
    out={tuple(sorted(t+((),)))}
    for i,child in enumerate(t):
        out.update(tuple(sorted(t[:i]+(v,)+t[i+1:])) for v in leaves(child))
    return out

@cache
def size(t):
    return 1+sum(map(size,t))

@cache
def gamma(t):
    return size(t)*prod(map(gamma,t))

def verify():
    A,b=tableau()
    assert len(A)==len(b)==22
    c=[sum(row,F(0)) for row in A]
    D=lcm(*(v.denominator for row in A for v in row),*(w.denominator for w in b))
    assert factorial(13)**3 % D==0
    B=[int(w*D) for w in b]
    assert all(F(z,D)==w for z,w in zip(B,b))
    taps=[[(j,int(v*D)) for j,v in enumerate(row) if v] for row in A]
    assert all(F(v,D)==A[i][j] for i,row in enumerate(taps) for j,v in row)
    trees={()}
    advances={}
    total=0
    for n in range(1,14):
        target=D**n
        for t in trees:
            u=tuple(prod(z[i] for z in (advances[ch] for ch in t)) for i in range(len(A)))
            assert gamma(t)*sum(w*x for w,x in zip(B,u))==target,(n,t)
            if n<13: advances[t]=tuple(sum(v*u[j] for j,v in row) for row in taps)
        total+=len(trees)
        print(n,len(trees),flush=True)
        if n<13: trees=set().union(*(leaves(t) for t in trees))
    assert total==20299
    defect=sum(w*x**13 for w,x in zip(b,c))-F(1,14)
    assert defect!=0
    print("Conditions:",total,"; common denominator:",D)
    print("Order-14 bush defect:",defect)
    # g_k=(6 A C-2 C²)^k c is a pure rooted linear combination for k>=1.
    g=c[:]
    for _ in range(6):
        g=[6*sum(a*c[j]*g[j] for j,a in enumerate(row))-2*c[i]**2*g[i]
           for i,row in enumerate(A)]
    unit_defect=sum(w*x for w,x in zip(b,g))
    assert unit_defect == -prod(F(2,2*m+1)**2 for m in range(7))/8
    assert unit_defect == F(-2048,18261468225)
    assert factorial(13)**3 % unit_defect.denominator==0
    print("Pure grade-13 unit defect:",unit_defect)
    obj={"A":[list(map(str,row)) for row in A],"b":list(map(str,b)),"c":list(map(str,c))}
    destination=Path(__file__).with_name("tableau.json")
    if '--write' in sys.argv: destination.write_text(json.dumps(obj,indent=2)+"\n")
    else: assert obj==json.loads(destination.read_text())

if __name__=="__main__":
    verify()
