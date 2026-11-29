#!/usr/bin/env python3
"""Independent integer rooted replay of the paid 17-row exact-order-11 near-candidate."""
from fractions import Fraction as Q
from functools import cache
from pathlib import Path
from math import factorial,prod,gcd
import json,sys
J=json.loads(Path(sys.argv[1]).read_text())
D=J['common_denominator']
A=[[Q(v) for v in row] for row in J['A']]
b=list(map(Q,J['b']))
c=list(map(Q,J['c']))
n=len(A); assert n==17 and D>0
def sc(q):
    x=q*D;assert x.denominator==1
    return x.numerator
M=[[(j,sc(q)) for j,q in enumerate(row) if q] for row in A]
B=list(map(sc,b))
assert all(not any(row[i+1:]) for i,row in enumerate(A))
assert [sum(row) for row in A]==c
@cache
def masks(n):
    if n==0:return ((),)
    out=[]
    for j in range(1,n+1):
        for u in trees(j):
            for w in masks(n-j):
                if not w or (size(u),u)<=(size(w[0]),w[0]):
                    out.append((u,*w))
    return tuple(out)
@cache
def trees(n):return masks(n-1)
@cache
def size(t):return 1+sum(size(a) for a in t)
@cache
def dens(t):return size(t)*prod(dens(a) for a in t)
@cache
def tap(t):
    u=Phi(t)
    return tuple(sum(a*u[k] for k,a in r) for r in M)
@cache
def Phi(t):
    return tuple(prod(child[j] for child in map(tap,t)) for j in range(n))


from collections import Counter
from functools import reduce
for k in range(1,13):
 T=trees(k);E=[(t,Q(dens(t)*sum(a*x for a,x in zip(B,Phi(t),strict=True)),D**k)-1) for t in T];E=[(t,e)for t,e in E if e]
 print('graft',k,len(T),len(T)-len(E),len(E),'gcd',reduce(gcd,(abs(e.numerator)for _,e in E),0))
 assert len(T)==[1,1,2,4,9,20,48,115,286,719,1842,4766][k-1]
 assert len(E)==(1680 if k==12 else 0)
 if E:
  by=dict(E)
  t0=((),(),(),(),((),(),(),((),())))
  t1=((),(),((),(((),(),((),())),)))
  n0,n1=73693400406650707,20860666459781823469
  assert by[t0]==Q(n0,88985796374882194292736)
  assert by[t1]==Q(n1,188329727777528453529600)
  assert 6850416097404210947*n0-24200111601969112*n1==1
  print('two grade-12 fixtures',by[t0],by[t1],'integer numerator Bezout = 1')
  print('first failure',E[0],'distinct density-normalized failures',len(set(e for _,e in E)))
