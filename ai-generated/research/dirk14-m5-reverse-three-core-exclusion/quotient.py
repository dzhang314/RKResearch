#!/usr/bin/env python3
"""Exact quotient diagnostics, independent of the original M5 manuscript."""
from fractions import Fraction as Q

def tab(rows, cols, rule):
    return tuple(tuple(rule(i,j) for j in range(cols)) for i in range(rows))

def diag(ys):
    return tab(len(ys),len(ys),lambda i,j: ys[i] if i==j else 0)

def mul(A,B):
    assert len(A[0])==len(B)
    return tab(len(A),len(B[0]),lambda i,j: sum(a*B[k][j] for k,a in enumerate(A[i])))

def add(A,B,sign=1):
    assert len(A)==len(B) and len(A[0])==len(B[0])
    return tab(len(A),len(A[0]),lambda i,j: A[i][j]+sign*B[i][j])

def cm(Y,N):
    return add(add(mul(Y,N),mul(N,Y),-1),mul(N,N),-1)

ys=(0,2,3,2,3,2,4)
remaining=(0,4,5,6)
n,r=len(ys),len(remaining)
goes=(0,2,1,2,1,2,3)
assert all(ys[remaining[j]]==ys[i] and remaining[j]>=i for i,j in enumerate(goes))
I=diag([1]*n)
E=tab(n,r,lambda i,j: int(i==remaining[j]))
P=tab(r,n,lambda i,j: int(i==goes[j]))
C=diag(ys)
C1=diag([ys[i] for i in remaining])
N=tab(n,n,lambda i,j: Q((i+2)**2+(j+5)**3-(i+3)*(j+1)**2,11+i+j)
      if i and i>=j else Q(0))
U=add(I,mul(E,P),-1)
Np=mul(mul(P,N),E)
assert mul(P,E)==diag([1]*r) and mul(U,U)==U and mul(P,U)==tab(r,n,lambda *_:0)
assert all(sum(row[j] for row in U)==0 for j in range(n))
assert mul(P,C)==mul(C1,P) and mul(C,E)==mul(E,C1)
assert all(Np[i][j]==0 for i in range(r) for j in range(i+1,r)) and not any(Np[0])
assert mul(Np,P)==add(mul(P,N),mul(mul(P,N),U),-1)
expansion=add(add(add(add(mul(mul(C,N),U),mul(mul(N,U),C),-1),
                    mul(mul(N,U),N),-1),mul(mul(N,N),U),-1),mul(mul(mul(N,U),N),U))
assert add(mul(cm(C1,Np),P),mul(P,cm(C,N)),-1)==mul(P,tab(n,n,lambda i,j:-expansion[i][j]))
assert any(v for row in expansion for v in row)
print("seven physical rows, three removed axes, four retained rows; exact nontrivial commutator correction OK")

# Two allowed primitive degrees and the m=5 commutator.
head_deg={5:0,6:1,7:2}
for scalar_degree in (5,6):
    assert head_deg[scalar_degree] == scalar_degree-5
    assert head_deg[scalar_degree+1] == scalar_degree-4
    assert head_deg[scalar_degree+1] >= head_deg[5+1]
assert head_deg[5+2]==2
assert 2*(1+4)==10 <= 13
print("primitive input/output grades 5→6 and 6→7; commutator 5→7; signed scalar hull square 10≤13")
