#!/usr/bin/env python3
"""Independent numerical-polynomial representations of the paid leading reads."""
from fractions import Fraction as Q
from math import prod
from sys import argv
assert len(argv)==2 and argv[1] in ("fast","direct")
direct=argv[1]=="direct"

def emul(a,b):
    c=[Q(0)]*(len(a)+len(b)-1)
    for i,u in enumerate(a):
        for j,v in enumerate(b):
            c[i+j]+=u*v
    return c

def interpol(pts,ys):
    m=len(pts)
    if direct:
        M=[[x**i for i in range(m)]+[q] for x,q in zip(pts,ys)]
        for j in range(m):
            k=next(k for k in range(j,m) if M[k][j])
            M[j],M[k]=M[k],M[j]
            M[j]=[u/M[j][j] for u in M[j]]
            for k in range(m):
                if k!=j:
                    c=M[k][j]
                    M[k]=[a-c*b for a,b in zip(M[k],M[j])]
        return [row[-1] for row in M]
    result=[Q(0)]*m
    for i,(x,y) in enumerate(zip(pts,ys)):
        other=pts[:i]+pts[i+1:]
        card=[Q(1)]
        for z in other:
            card=emul(card,[-z,Q(1)])
        scale=y/prod(x-z for z in other)
        result=[a+scale*b for a,b in zip(result,card)]
    return result

for m in (12,13):
    t=13-m
    d_f=6-t
    X=tuple(Q(i*i+3,17) for i in range(m))
    v=[Q(i*i-7*i+6) for i in range(m-2)]
    val=lambda f,x:sum(a*x**i for i,a in enumerate(f))
    U=[val(v,x) for x in X]
    C=interpol(X,U)
    assert C==v+[0,0]
    wt=[1/prod(x-z for z in X if z!=x) for x in X]
    assert sum(a*b for a,b in zip(wt,U))==0
    assert sum(x*a*b for x,a,b in zip(X,wt,U))==0
    assert sum(a*x**(m-1) for a,x in zip(wt,X))==1
    assert max((2-t)+(m-3),2*d_f)<m
    assert (2-t)<=1 if m==12 else t==0
    print("Head labels, paid rational numerator fit degree, square degree",m,m-3,2*d_f)
