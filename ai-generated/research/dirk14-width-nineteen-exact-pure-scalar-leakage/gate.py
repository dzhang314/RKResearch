#!/usr/bin/env python3
"""Exact rational leakage basis, independent moment and remainder paths."""
from fractions import Fraction as F
import sys
assert sys.argv[1:] in ([],["fast"],["direct"])
direct=sys.argv[1:]==["direct"]

def norm(a):
    a=[F(x) for x in a]
    while a and a[-1]==0: a.pop()
    return a
def scale(a,c): return norm(c*x for x in a)
def add(a,b):
    return norm((a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0)
                for i in range(max(len(a),len(b))))
def sub(a,b): return add(a,scale(b,-1))
def mul(a,b):
    out=[F(0)]*max(0,len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): out[i+j]+=x*y
    return norm(out)
def rem(a,b):
    a=norm(a)
    while a and len(a)>=len(b):
        k=len(a)-len(b)
        a=sub(a,[F(0)]*k+scale(b,a[-1]/b[-1]))
    return a
def diff(a): return norm(i*a[i] for i in range(1,len(a)))
def integ(a): return [F(0)]+[x/F(i+1) for i,x in enumerate(a)]
def rk(M):
    M=[list(map(F,row)) for row in M]; n=len(M); r=0
    for j in range(len(M[0])):
        k=next((k for k in range(r,n) if M[k][j]),None)
        if k is None: continue
        M[k],M[r]=M[r],M[k]
        M[r]=[x/M[r][j] for x in M[r]]
        for k in range(r+1,n):
            q=M[k][j]
            M[k]=[x-q*y for x,y in zip(M[k],M[r])]
        r+=1
    return r

L=norm([-1,56,-756,4200,-11550,16632,-12012,3432])
D=norm([1,-27,225,-825,1485,-1287,429])
G=[F(0)]+D
H=mul([-1,1],G)
assert scale(diff(L),F(1,56))==D
T0=sub(integ(G),scale(H,F(1,8)))
T1=scale(mul([0,1],add(L,scale(mul([1,-1],diff(L)),F(1,7)))),F(1,56))
T=T0 if direct else T1
assert T0==T1 and len(T)==8 and sum(T)==F(1,56) and T[0]==0
assert not rem(sub(T,scale(mul([0,1],L),F(1,56))),D)
p,q=L,D
while q:
    p,q=q,rem(p,q)
assert len(p)==1
prev=T
basis=[]
total=0
for j in range(8,14):
    i=j-8
    u=rem([F(0)]*i+T,H) if direct else prev
    assert u[0]==0 and len(u)<=8
    if direct:
        assert u==prev
    prev=rem([F(0)]+prev,H)
    basis.append(u+[F(0)]*(8-len(u)))
    assert rk(basis)==len(basis)==j-7
    for row in basis:
        for a in range(14-j):
            moment=(sum(x/F(k+a+1) for k,x in enumerate(row)) if direct
                      else sum(integ([F(0)]*a+row)))
            assert moment==0
            total+=1
assert total==56
print("Unavoidable T: degree 7, literal T(0)=0 and T(1)=1/56; coprime proper fixed residues.")
print(f"Six pure scalar leakage bases, all {total} paid exact moments and independent reduced columns.")
