#!/usr/bin/env python3
from fractions import Fraction as Q
import sys

direct=sys.argv[1]=='direct'
# Test the linear proof with signed, repeated-clock controls. These are not RK tableaux.
clock=list(map(Q,[2,3,-1,3,1,3]))
U=list(map(Q,[0,2,0,-3,0,5]))
p=1
keep=[i for i in range(6) if i!=p]
def dot(a,b): return sum(x*y for x,y in zip(a,b))
def mv(A,v): return [dot(r,v) for r in A]
def mm(A,B): return [[dot(r,c) for c in zip(*B)] for r in A]
Pi=[[Q(i==j)-Q(j==p)*U[i]/U[p] for j in range(6)] for i in keep]
E=[[Q(i==j) for j in keep] for i in range(6)]
N=0
for s in (-5,-1,0,4,7):
    T=[[Q(s+3*i-5*j) if j<=i else Q(0) for j in range(6)] for i in range(6)]
    for i in range(p,6):
        T[i][p]+=(s*U[i]-dot(T[i],U))/U[p]
    assert mv(T,U)==[s*a for a in U]
    if direct:
        Tp=mm(mm(Pi,T),E)
        assert mm(Tp,Pi)==mm(Pi,T)
        assert all(Tp[i][j]==0 for i in range(5) for j in range(i+1,5))
    else:
        def pi(z):return [z[i]-z[p]*U[i]/U[p] for i in keep]
        def embed(z):return z[:p]+[Q(0)]+z[p:]
        for j in range(6):
            z=[Q(i==j) for i in range(6)]
            assert pi(mv(T,embed(pi(z))))==pi(mv(T,z))
    assert all(Pi[i][j]==0 or clock[j]==clock[keep[i]] for i in range(5) for j in range(6))
    N+=1

print(f'{N} exact signed causal eigenline quotient checks.')
