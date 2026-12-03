#!/usr/bin/env python3
"""Replay actual four-row local profiles and the sharp principal-block trace."""
import sys
from fractions import Fraction as F
from itertools import product
assert sys.argv[1:] in ([],["fast"],["direct"])
direct = sys.argv[1:] == ["direct"]

def dot(x,y): return sum(a*b for a,b in zip(x,y))
def tr(A): return sum(A[i][i] for i in range(len(A)))
def wgt(v):
    result=[]
    for i,x in enumerate(v):
        z=F(1)
        for j,y in enumerate(v):
            if i!=j: z*=x-y
        result.append(1/z)
    return result
def act(e,A): return [dot(e,col) for col in zip(*A)]

n=zeros=pairs=0
for vv,eta,xi,z3,z4 in product([(1,2,3,1),(1,2,3,2),(-2,1,4,4),
                               (1,2,4,7),(0,2,4,7),(1,0,4,7),(1,2,4,0)],
                               [F(1,9),F(5,7)], [F(-1,3),F(7,8)],
                               [F(0),F(3,10)], [F(4,9),F(-2,11)]):
    v=list(map(F,vv)); p,q,r,s=v
    assert len(set(v[:3]))==3
    E0=wgt(v[:3])+[0]
    if s in v[:3]:
        i=v[:3].index(s)
        d=[F(int(j==i)-int(j==3)) for j in range(4)]
        assert not any(di*(x-s) for di,x in zip(d,v))
        assert all(E0[j] for j in range(3))
        pairs+=1
    else:
        d=wgt(v)
        assert dot(d,[x**3 for x in v]) == 1
        assert dot(d,[x**2 for x in v]) == 0
        Dv=[x*y for x,y in zip(d,v)]
        assert dot(Dv,[x**2 for x in v]) == 1
    assert sum(d)==dot(d,v)==0 and d[3]!=0
    assert sum(E0)==dot(E0,v)==0 and E0[2]!=0
    if p:
        a1,a2=xi,eta
        chi=(xi-eta)/p
    else:
        assert q
        a1,a2=eta,xi
        chi=F(-13,5)
        zeros+=1
    A=[[a1,0,0,0],[eta+chi*q-a2,a2,0,0]]
    for j,diag in [(2,z3),(3,z4)]:
        T=eta+chi*v[j]-diag
        S=(xi-diag)*v[j]
        if direct:
            t0=(S-q*T)/(p-q)
            t1=T-t0
        else:
            t1=(S-p*T)/(q-p)
            t0=T-t1
        A.append([t0,t1,0,0])
        A[-1][j]=diag
    assert [sum(row) for row in A]==[eta+chi*x for x in v]
    assert [dot(row,v) for row in A]==[xi*x for x in v]
    assert act(E0,A)==[z3*x for x in E0]
    D1=act(d,A)
    V1=[x-z4*y for x,y in zip(D1,d)]
    if direct:
        assert V1==[V1[2]/E0[2]*z for z in E0]
        assert tr(A)-(z3+z4)==eta+xi
    else:
        assert sum(V1)==dot(V1,v)==V1[3]==0
        assert V1[2]*E0[0]==V1[0]*E0[2] and V1[2]*E0[1]==V1[1]*E0[2]
        assert A[0][0]+A[1][1]==xi+eta
    assert A[1 if p else 0][1 if p else 0]==eta
    n+=1
assert (n,pairs,zeros)==(112,48,16)
print(f"Actual four-raw profiles: {n} exact trace controls, {pairs} repeated-pair and {zeros} first-zero realizations.")
