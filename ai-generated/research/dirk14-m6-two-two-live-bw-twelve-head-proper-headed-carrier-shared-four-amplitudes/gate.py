#!/usr/bin/env python3
from fractions import Fraction as Q
from itertools import combinations
from math import prod
import sys

direct=sys.argv[1]=='direct'
n=[0,0,0,0]
values=map(Q,[-8,-4,-1,0,3,11])
for v in combinations(values,4):
    if direct:
        d=[]
        for i in range(4):
            left=[x for k,x in enumerate(v) if k!=i]
            d.append((-1)**(3+i)*prod(y-x for x,y in combinations(left,2)))
        lead=sum(a*x**3 for a,x in zip(d,v))
        d=[a/lead for a in d]
    else:
        d=[1/prod(x-y for y in v if x!=y) for x in v]
    assert [sum(a*x**k for a,x in zip(d,v)) for k in range(4)]==[0,0,0,1]
    for p in range(4):
        for k in [-2,-1]+[i for i,x in enumerate(v) if x!=0]:
            if k<0:
                f=Q(7)
                g=Q(0) if k==-2 else Q(2)
                L,B=Q(3),Q(1)
                b=[a*(L+B*x)/(f+g*x) for a,x in zip(d,v)]
            else:
                g=Q(-4)
                f=-g*v[k]
                L,B=2*f,2*g
                b=[2*a+Q(7)*(i==k) for i,a in enumerate(d)]
            assert b[p]!=0 and sum(bi*x*x for bi,x in zip(b,v))!=0
            C=b[p]/d[p]
            q=[bi*(f+g*x) for bi,x in zip(b,v)]
            for i in range(4):
                if i==p: continue
                if direct:
                    beta=(b[i]*d[p]-d[i]*b[p])/d[p]
                    R=(b[i]*v[i]*d[p]-d[i]*b[p]*v[p])/d[p]
                    U=(q[i]*d[p]-q[p]*d[i])/d[p]
                else:
                    beta=b[i]-C*d[i]
                    R=b[i]*v[i]-C*d[i]*v[p]
                    U=f*beta+g*R
                assert U==f*beta+g*R==B*d[i]*(v[i]-v[p])!=0
                if k>=0 and k!=p:
                    assert (beta!=0)==(i==k)
                    if not beta:
                        assert R!=0 and b[i]!=0
                else: assert beta!=0
            j=0 if k==-2 else (1 if k==-1 else (2 if k==p else 3))
            n[j]+=1
print(f'Exact shared four-amplitude controls: constant {n[0]}, no root {n[1]}, pivot root {n[2]}, retained root {n[3]}.')
