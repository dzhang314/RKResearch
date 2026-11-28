from fractions import Fraction as Q
from itertools import combinations,permutations
from math import prod,gcd,factorial
from collections import Counter
import sys

def mul(p,q):
 z=[Q(0)]*(len(p)+len(q)-1)
 for i,a in enumerate(p):
    for j,b in enumerate(q):z[i+j]+=a*b
 return z

def weights(X):
 return {x:sum(v/Q(i+1) for i,v in enumerate(poly(t for t in X if t!=x)))/prod(x-t for t in X if t!=x) for x in X}
def poly(X):
 p=[Q(1)]
 for t in X:p=mul(p,[-t,1])
 return p
def mode(a,b):
 yield b**3/6
 if b in (-a,2*a):yield b*a*a/6
def paid(q):
 d=q.denominator
 while (g:=gcd(d,factorial(12)))>1:d//=g
 return d==1

def solve(A,b):
 R=[list(r)+[v] for r,v in zip(A,b)]; n=len(A[0]); i=0
 for k in range(n):
    p=next((p for p in range(i,len(R)) if R[p][k]),None)
    if p is None:continue
    R[i],R[p]=R[p],R[i]; R[i]=[x/R[i][k] for x in R[i]]
    for p in range(i+1,len(R)):
        if R[p][k]:R[p]=[x-R[p][k]*y for x,y in zip(R[p],R[i])]
    i+=1
 return all(any(r[:-1]) or not r[-1] for r in R)

def passed(V,G,W):
 z=V[-1]; y=1-z
 rows=[[W[t]*(1-t)**k for t in V] for k in range(4)]
 rows.append([G[t] for t in V])
 return solve(rows,[W[z]*y,W[z]*y*y/2,W[z]*y**3/3+G[z],W[z]*y**4/4+3*y*G[z]/2,y*G[z]/2])
