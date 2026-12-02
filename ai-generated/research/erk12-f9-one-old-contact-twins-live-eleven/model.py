"""Actual causal low rows of the F9 / same-clock old-and-q / two-contact chart."""
from math import prod
from itertools import product
from fractions import Fraction

RAT=Fraction

def dot(a,b):return sum((x*y for x,y in zip(a,b)))
def ev(p,y):
    q=0
    for x in reversed(p):q=y*q+x
    return q
def mul(p,q):
    S=[0]*(len(p)+len(q)-1)
    for i,a in enumerate(p):
        for j,b in enumerate(q):
            S[i+j]+=a*b
    return S
def div(a,n):return Fraction(a,n) if isinstance(a,int) else a/n
def I(p):return [0]+[div(a,i+1)for i,a in enumerate(p)]
def nd(xs):
    S=[1]
    for x in xs:
        S=mul(S,[-x,1])
    return S
def solve(M,b,pivot=True):
    n=len(M);M=[list(row)+[x]for row,x in zip(M,b,strict=True)]
    for k in range(n):
        i=next(i for i in range(k,n) if M[i][k]!=0) if pivot else k
        M[k],M[i]=M[i],M[k]
        w=M[k][k]
        assert w!=0
        M[k]=[u/w for u in M[k]]
        for i in range(n):
            if i!=k:
                z=M[i][k]
                M[i]=[u-z*v for u,v in zip(M[i],M[k])]
    return [r[-1]for r in M]
def cardinal(T):
    L=[nd(T[:j]+T[j+1:])for j in range(len(T))]
    g=[sum(div(c,i+1) for i,c in enumerate(p))for p in L]
    m=[u/ev(p,t) for u,p,t in zip(g,L,T,strict=True)]
    return g,m
