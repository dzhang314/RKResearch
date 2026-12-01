#!/usr/bin/env python3
"""Fixed-coefficient determinant checks for the second physical nongrid read."""
from math import isqrt
from itertools import permutations
from sys import argv

D=[1,-27,225,-825,1485,-1287,429]
arg=argv[1] if len(argv)>1 else "stdlib"
assert len(argv)<=2 and arg in {"stdlib","both"}
def add(a,b):
    c=[0]*max(len(a),len(b))
    for i,x in enumerate(a):c[i]+=x
    for i,x in enumerate(b):c[i]+=x
    while c and c[-1]==0:c.pop()
    return c
def scale(a,v):return [v*x for x in a]
def mul(a,b):
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):c[i+j]+=x*y
    while c and c[-1]==0:c.pop()
    return c
def power(a,n):
    r=[1]
    for _ in range(n):r=mul(r,a)
    return r
x=[0,1];H=[1,-4,1];g=[0,-1,-1]
X=[H,mul(x,H),g]
S1=add(add(X[0],X[1]),X[2])
S2=add(add(mul(X[0],X[1]),mul(X[0],X[2])),mul(X[1],X[2]))
S3=mul(mul(X[0],X[1]),X[2])
M1=[-1,4,-6,5];M3=mul([1,-3,1],[5,-14,5])
def primitive(d):
    return add(add(scale(power(d,3),12),scale(mul(S1,power(d,2)),-15)),
               add(scale(mul(S2,d),20),scale(S3,-30)))
assert primitive(X[0])==scale(mul(power(H,2),M1),3)
assert primitive(X[2])==scale(mul([0,0,1,1],M3),3)
print("exact integer marked primitive factors")

def at(f,x,p):
    z=0
    for c in reversed(f):z=(z*x+c)%p
    return z
def determinant(A,p):
    A=[row[:] for row in A]
    z=1
    for i in range(len(A)):
        j=next((j for j in range(i,len(A)) if A[j][i]%p),None)
        if j is None:return 0
        if i!=j:A[i],A[j]=A[j],A[i];z=-z
        z=z*A[i][i]%p
        v=pow(A[i][i],-1,p)
        for j in range(i+1,len(A)):
            r=A[j][i]*v%p
            if r:A[j]=[(a-r*b)%p for a,b in zip(A[j],A[i])]
    return z%p
for p in (1237,1361,202751,202987):
    assert p>7 and 429%p and all(p%i for i in range(2,isqrt(p)+1))
    roots=[a for a in range(p) if at(D,a,p)==0]
    assert len(roots)==6 and 0 not in roots and 1 not in roots
    rs=roots+[1]
    if arg=="both":
        from flint import fmpz_mod_poly_ctx
        C=fmpz_mod_poly_ctx(p)
    c1=c3=1;count=0
    for b,z in permutations(rs,2):
        q=[z+b,b-4*z,z]
        m=[[0]*5 for _ in range(5)]
        for i in range(2):m[i][i:i+4]=M1[::-1]
        for i in range(3):m[i+2][i:i+3]=q[::-1]
        a=determinant(m,p)
        assert a
        if arg=="both":assert C(q).gcd(C(M1)).is_one()
        c1=c1*a%p
        r=z*pow(b,-1,p)%p
        a3=at(M3,r,p)
        assert a3
        c3=c3*a3%p;count+=1
    assert count==42
    print(p,"42 first-or-second resultants and 42 third scalar values nonzero",c1,c3)
