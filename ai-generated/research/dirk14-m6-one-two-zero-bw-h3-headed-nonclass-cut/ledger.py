#!/usr/bin/env python3
"""Two exact reconstructions of the local signed three-site fit."""
from fractions import Fraction as Q
from itertools import combinations, permutations
from math import prod
from sys import argv
assert argv[1:] in ([],['direct'])
direct=argv[1:]==['direct']

def solve(m):
    M=[list(map(Q, row)) for row in m]
    n=len(M)
    for i in range(n):
        k=next(k for k in range(i,n) if M[k][i])
        M[i],M[k]=M[k],M[i]
        w=M[i][i]
        M[i]=[v/w for v in M[i]]
        for k in range(n):
            if i!=k:
                w=M[k][i]
                M[k]=[b-w*a for a,b in zip(M[i],M[k])]
    return tuple(row[-1] for row in M)

num=0
for a,b in combinations((-3,-2,-1,1,2,3),2):
    R=(0,a,b)
    for W in (-4,-3,-2,-1,1,2,3,4):
        if W in R:
            continue
        if direct:
            d=solve([tuple(x**i for x in R)+(W**i,) for i in range(3)])
            ell=solve([tuple(x**i for x in R)+(v,) for i,v in enumerate((0,0,1))])
        else:
            d=tuple(prod(Q(W-y,x-y) for y in R if y!=x) for x in R)
            ell=tuple(Q(1,prod(x-y for y in R if y!=x)) for x in R)
        assert all(d) and all(ell)
        assert tuple(sum(c*x**i for c,x in zip(d,R)) for i in range(3))==(1,W,W*W)
        assert tuple(sum(c*x**i for c,x in zip(ell,R)) for i in range(3))==(0,0,1)
        assert len({e/z for e,z in zip(ell,d)})==3
        for k in (1,2):
            # Exactly one nonzero signed ghost has a prescribed zero
            # read; the true clean coefficient then stays nonzero.
            taps=solve(((ell[0],ell[k],0),(1,0,1))) if direct else (Q(1),-ell[0]/ell[k])
            assert taps[1] and sum(t*e for t,e in zip(taps,(ell[0],ell[k])))==0
            assert sum(t*e for t,e in zip(taps,(d[0],d[k])))!=0
        num+=1
print("three-live signed interpolation and opposed taps",num)

num=0
for a,b in permutations((-3,-2,-1,1,2,3),2):
    for W in (a,b):
        d=solve(((1,1,1),(a,b,W))) if direct else (Q(W-b,a-b),Q(W-a,b-a))
        assert sorted(d)==[0,1] and sum(z*x*x for z,x in zip(d,(a,b)))==W*W
        num+=1
print("two-site collapse to one signed head",num)
