#!/usr/bin/env python3
from fractions import Fraction as Q
from sys import argv
assert argv[1:] in ([],["direct"])
direct=bool(argv[1:])
cases=(((-2,2,0),(-5,5,7),(3,3,9)),((2,-3,1,0),(4,1,-2,3),(4,4,4,8)))
for dd,bb,ww in cases:
    d=list(map(Q,dd)); b=list(map(Q,bb)); w=list(map(Q,ww))
    assert sum(d)==0 and d[0]
    k=b[0]/d[0]
    if direct:
        M=[[Q(i==j)-d[i]*int(j==0)/d[0] for j in range(len(d))] for i in range(1,len(d))]
        act=lambda v:[sum(x*y for x,y in zip(row,v)) for row in M]
        beta=act(b); bw=act([u*v for u,v in zip(b,w)])
    else:
        beta=[b[i]-k*d[i] for i in range(1,len(d))]
        bw=[b[i]*w[i]-k*d[i]*w[0] for i in range(1,len(d))]
    assert bw==[a*z for a,z in zip(beta,w[1:])]
    assert all(z==0 or a!=0 for a,z in zip(beta,bw))
print("Exact retained ordinary-amplitude charge in two and three physical-carrier examples verified.")
