#!/usr/bin/env python3
"""Independent signed origin location controls for the actual additive origin mass."""
from fractions import Fraction as F
from itertools import product
import sys
direct=sys.argv[1]=="direct"
def weights(z,m):
    if direct:
        A=[[v**i for v in z]+[m[i]] for i in range(len(z))]
        for j in range(len(z)):
            p=next(i for i in range(j,len(z)) if A[i][j])
            A[p],A[j]=A[j],A[p]; t=A[j][j]
            A[j]=[v/t for v in A[j]]
            for i in range(len(z)):
                if i==j:continue
                t=A[i][j]
                A[i]=[u-t*v for u,v in zip(A[i],A[j])]
        return [r[-1] for r in A]
    rr=[]
    for x in z:
        P=[F(1)]; den=F(1)
        for v in z:
            if v==x:continue
            P=[(P[i-1] if i else 0)-v*(P[i] if i<len(P) else 0)
               for i in range(len(P)+1)]
            den*=x-v
        rr.append(sum(u*v for u,v in zip(P,m))/den)
    return rr
n=0
for a,b,c,L in product([F(-9,7),F(5,7)],[F(-3,4),F(3,5)],[F(-6,5),F(8,11)],[F(-2,11),F(1,4)]):
    z=[F(0),a,b,c]
    assert len(set(z))==4
    d=weights(z,[0,0,0,L])
    assert all(d)
    ordinary=[6*d[0]+F(1,56),*(6*v for v in d[1:])]
    assert [sum(b*x**n for b,x in zip(ordinary,z)) for n in range(4)]==[F(1,56),0,0,6*L]
    assert all(b-6*v==0 for b,v in zip(ordinary[1:],d[1:])) and ordinary[0]-6*d[0]==F(1,56)
    e3=weights(z[:3],[0,0,L]); assert all(e3)
    n+=1
assert n==16
print("16 signed sharp origin kernels; raw1 retains exactly 1/56 after causal d compensation.")
