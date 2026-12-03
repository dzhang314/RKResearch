#!/usr/bin/env python3
"""Two independent exact signed square-profile evaluations, not tableaux."""
from fractions import Fraction as Q
from math import prod
from sys import argv
assert argv[1:] in ([], ["direct"])
direct=bool(argv[1:])

def local(nodes, x, mass):
    if not direct:
        return [mass*prod((x-z)/(y-z) for z in nodes if z!=y) for y in nodes]
    mat=[[y**j for y in nodes]+[mass*x**j] for j in range(3)]
    for i in range(3):
        k=next(k for k in range(i,3) if mat[k][i]!=0)
        mat[k],mat[i]=mat[i],mat[k]
        t=mat[i][i]
        mat[i]=[v/t for v in mat[i]]
        for k in range(3):
            if k!=i:
                t=mat[k][i]
                mat[k]=[v-t*w for v,w in zip(mat[k],mat[i])]
    return [row[-1] for row in mat]

G=[Q(j,8) for j in range(7)]
J=[G[i] for i in (0,2,4)]
f=[t for t in G if t not in J]
u=Q(-3,2)
M=Q(5,7)
for e in (0,1):
    m=12-e
    hh=f[-1:] if e else []
    k=J[:2]+[Q(i+3) for i in range(m-2)]
    front=[]
    for t in hh+k:
        W=-prod(t-z for z in f)/u
        mass=u*M/prod(t-z for z in hh+k if z!=t)
        nodes=[W-2,W+1,W+4]
        d=local(nodes,W,mass)
        mus=[sum(di*xi**j for di,xi in zip(d,nodes)) for j in range(3)]
        assert mus==[mass*W**j for j in range(3)]
        front.append((t,mus))
        gt=prod(t-z for z in G)
        st=u*prod(t-z for z in J)
        assert gt*mus[1]+st*mus[2]==0
        if t in hh:
            assert mus[0] and mus[1:]==[0,0]
        else:
            assert W and all(d)  # unequal actual amplitudes with the same pooled moments
    for j,deg in enumerate((10,6,2)):
        for y in range(deg+1):
            assert sum(t**y*mus[j] for t,mus in front)==0
    assert 2*len(f)-len(hh)==m-4
for m,h,e in ((11,3,1),(12,3,0),(12,2,1),(13,2,0),(13,1,1),(14,1,0),(14,0,1)):
    assert 14-2*h-e-(m-4)==3-h
print("Both exact signed fourth-head square profiles and the seven-to-two degree guard verified.")
