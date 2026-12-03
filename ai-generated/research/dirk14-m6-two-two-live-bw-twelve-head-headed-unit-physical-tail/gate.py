#!/usr/bin/env python3
"""Exact signed three-amplitude shifted-unit controls."""
from fractions import Fraction as Q
from itertools import product
import sys
direct=sys.argv[1]=="direct"
def weights(z,S):
    if not direct:
        out=[]
        for i in range(3):
            j,k=[j for j in range(3) if j!=i]
            out.append(S*z[j]*z[k]/((z[i]-z[j])*(z[i]-z[k])))
        return out
    A=[[z[j]**i for j in range(3)]+[S if i==0 else Q(0)] for i in range(3)]
    for i in range(3):
        j=next(j for j in range(i,3) if A[j][i])
        A[i],A[j]=A[j],A[i]
        d=A[i][i]; A[i]=[v/d for v in A[i]]
        for j in range(3):
            if j!=i:
                d=A[j][i]; A[j]=[x-d*y for x,y in zip(A[j],A[i])]
    return [row[-1] for row in A]
n=0
for a,b,c,S,W in product((Q(-1,3),Q(7,6)),(Q(-2,3),Q(1,4)),(Q(-5,7),Q(2,7)),(Q(-8,9),Q(2,3)),(Q(-9,8),Q(1,3))):
    t=[a,b,c]
    w=weights(t,S)
    assert all(w)
    assert [sum(b*z**j for b,z in zip(w,t)) for j in range(4)]==[S,0,0,S*a*b*c]
    v=[z+W for z in t]
    mu=[sum(b*z**j for b,z in zip(w,v)) for j in range(4)]
    assert mu==[S,W*S,W*W*S,W**3*S+S*a*b*c]
    n+=1
assert n==32
print("32 exact signed shifted unit-triple kernels and the paid cube-residue identity.")
