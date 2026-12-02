#!/usr/bin/env python3
"""Exact diagnostics for the signed three-coordinate compensation, not an RK witness."""
from fractions import Fraction as Q
from itertools import combinations,product
from math import prod
from sys import argv
assert argv[1:] in ([],["direct"])
direct=bool(argv[1:])

def mv(A,x):
    if direct:return tuple(sum(a*u for a,u in zip(row,x)) for row in A)
    return tuple(sum(x[j]*A[i][j] for j in range(len(x))) for i in range(len(A)))

def dot(a,b):return sum(x*y for x,y in zip(a,b))
def pw(xs):return tuple(prod(q) for q in zip(*xs))
n=7
N=0
for p,j in combinations(range(1,n-1),2):
  s=n-1
  for dp,dj in product((-4,-1,0,2,5),repeat=2):
    dp,dj=Q(dp),Q(dj)
    if not dp+dj:continue
    for bj,bs in ((Q(3,8),Q(1,56)),(Q(-7,5),Q(4,9))):
      mass=dp+dj;eta=bj/bs
      b=[Q(i+1,7) for i in range(n)];b[p]=-bj;b[j]=bj;b[s]=bs
      kill=[Q(0)]*n;kill[p]=dj;kill[j]=-dp;kill[s]=eta*mass
      A=[[Q(2*i+k+3,11) if k<=i else Q(0) for k in range(n)] for i in range(n)]
      # Give the displayed line eigenvalue 2 on a lower triangle with A e_s=0.
      A[s][s]=Q(0)
      if dj:
        for i in range(p,j):A[i][p]=Q(2 if i==p else 0)
        for i in range(j,n):
          A[i][p]=(2*kill[i]+dp*A[i][j])/dj
        delete,keep=p,j
      else:
        for i in range(j,n):A[i][j]=2*kill[i]/kill[j]
        delete,keep=j,p
      assert mv(A,kill)==tuple(2*q for q in kill) and dot(b,kill)==0
      idx=tuple(i for i in range(n) if i!=delete)
      def T(x):
        y=list(x)
        if dj:y[j]=(dp*x[p]+dj*x[j])/mass
        y[s]=x[s]+eta*(x[j]-x[p])
        return tuple(y[i] for i in idx)
      def S(x):
        h=dict(zip(idx,x));h[delete]=h[keep]
        return tuple(h[i] for i in range(n))
      bh=tuple(b[i] if i!=keep else Q(0) for i in idx)
      assert not any(T(kill)) and T([Q(1)]*n)==(Q(1),)*(n-1)
      units=tuple(tuple(Q(i==k) for i in range(n)) for k in range(n))
      cols=tuple(T(mv(A,S(T(x)))) for x in units)
      assert all(T(mv(A,x))==u for x,u in zip(units,cols))
      assert all(dot(bh,T(x))==dot(b,x) for x in units)
      scaled=tuple(T(mv(A,S(tuple(Q(i==k) for i in range(n-1))))) for k in range(n-1))
      assert all(not c[i] for k,c in enumerate(scaled) for i in range(k))
      def stage(g,offset):
        x=[Q(i*i+offset+2*g,23) for i in range(n)]
        if g<=7:x[j]=x[p]
        if g<=5:x[s]=x[p]
        return tuple(x)
      for counts in ((3,4,6),(0,3,2,8),(9,4),(13,),(2,3,4,4)):
        xs=[stage(g,i) for i,g in enumerate(counts)]
        assert T(pw(xs))==pw(tuple(T(x) for x in xs))
      N+=1
print(N,"exact signed rank-one kernels, chronological quotients and truncated product controls")
