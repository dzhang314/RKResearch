#!/usr/bin/env python3
from fractions import Fraction as F
from itertools import product
import sys
mode=sys.argv[1]
for live,var,overlap in product(range(3),range(4),range(4)):
    if overlap>min(live,var):continue
    if live+var-overlap>=5:
        assert (live,var,overlap)==(2,3,0)
print('effective head support forces two exterior roots and three disjoint varying masks')
A=[[F(i*i-j+3,5) if j<=i else F(0) for j in range(6)] for i in range(6)]
c=[sum(row) for row in A]
def mv(M,v):return [sum(x*y for x,y in zip(row,v)) for row in M]
def mark(v):return [a*b for a,b in zip(c,v)]
def vecadd(x,y):return [a+b for a,b in zip(x,y)]
def sc(k,x):return [k*a for a in x]
for i in range(6):
    Z=[F(0) if j<i else F(2*j+1) for j in range(6)]
    a=mv(A,Z)
    if mode=='fast':
        k=vecadd(vecadd(mark(a),sc(-1,mv(A,mark(Z)))),sc(-1,mv(A,a)))
        assert k[i]==-A[i][i]**2*Z[i]
    else:
        row=[(c[i]-c[j])*A[i][j]-sum(A[i][l]*A[l][j] for l in range(6)) for j in range(6)]
        assert sum(x*y for x,y in zip(row,Z))==-A[i][i]**2*Z[i]
    B=[row[:] for row in A]
    B[i][i]=F(0)
    p=[(x-F(1,3))*(x+F(1,2))*v for x,v in zip(c,Z)]
    assert mv(B,p)[i]==0
for a,b,z in product(map(F,[-3,-1,2]),map(F,[-2,0,5]),map(F,[-4,-1,1,3])):
    if a==b:continue
    q=[a*b,-(a+b),F(1)]
    if mode=='fast':
        J=sum(q[i]*q[j]*z**(i+j+1)/(i+j+1) for i in range(3) for j in range(3))
        inner=sum((q[i]*z**i)*(q[j]*z**j)/(i+j+1) for i in range(3) for j in range(3))
        assert J==z*inner
    else:
        import sympy as S
        x=S.symbols('x')
        sq=(x-a)**2*(x-b)**2
        J=S.integrate(sq,(x,0,z))
        inner=S.integrate(sq.subs(x,z*x),(x,0,1))
        assert J==z*inner
    assert inner>0 and J!=0
print('literal diagonal refund and nonzero ideal square integral for both clock signs checked')
