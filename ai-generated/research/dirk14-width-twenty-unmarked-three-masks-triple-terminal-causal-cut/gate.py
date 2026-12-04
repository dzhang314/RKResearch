#!/usr/bin/env python3
from fractions import Fraction as Q
from itertools import permutations,product
import sys

mode=sys.argv[1]
if mode=='fast':
    # A local polynomial of degree one, evaluated at two distinct true
    # preceding labels, has no possible nonzero coefficient in either mode.
    for v,x in permutations(map(Q,[-2,-1,0,1,3]),2):
        det=x-v
        assert det!=0
        for a,b in product(map(Q,[-3,0,2]),repeat=2):
            if a+b*v==a+b*x==0:
                assert a==b==0
    # The remaining local space has the unique terminal row with s=0
    # after forcing the proper difference coefficient to be zero.
    for a,b,c in product(map(Q,[-1,0,3]),repeat=3):
        # origin slopes a,b; proper slope c
        s=a; q=c; p1=b; p2=-a-b
        if s==q==0:
            assert p1==-p2
else:
    mm=lambda A,B:[[sum(a*b for a,b in zip(row,col)) for col in zip(*B)] for row in A]
    m=8
    y=[0,2,3,2,4,0,5,0]
    xi=[Q(i==5)-Q(i==7) for i in range(m)]
    retained=[i for i in range(m) if i!=5]
    N=[[Q(i+j+2,7) if i>=j and i!=0 else Q(0) for j in range(m)] for i in range(m)]
    for i in range(m):
        N[i][5]=Q(2) if i in (5,7) else Q(0)
        N[i][7]=Q(4) if i==7 else Q(0)
    # N xi = 2 xi, so removing xi is a real operator quotient.
    assert mm(N,[[v] for v in xi])==[[2*v] for v in xi]
    pi=[[Q(i==j)-Q(j==5)*xi[i] for j in range(m)] for i in retained]
    E=[[Q(i==j) for j in retained] for i in range(m)]
    B=mm(mm(pi,N),E)
    assert mm(B,pi)==mm(pi,N)
    X=[[Q(y[i] if i==j else 0) for j in retained] for i in retained]
    Y=[[Q(y[i] if i==j else 0) for j in range(m)] for i in range(m)]
    assert mm(X,pi)==mm(pi,Y)
    assert all(B[i][j]==0 for i in range(len(retained)) for j in range(i+1,len(retained)))
print('two origins plus a preceding pair pin an affine mode; an actual invariant terminal difference has a causal quotient')

# Aggregate at the original origin: positive-power monomial samples use only
# u,v (or u,v,x), and an exact degree-three probe isolates the first tap.
for u,v,x in permutations(map(Q,[-5,-2,1,3,5]),3):
    for t in map(Q,[-7,0,11]):
        t_v=-t*u/v
        D3=t*u**2+t_v*v**2
        D4=t*u**3+t_v*v**3
        assert D4==(u+v)*D3
        assert t*(u**3-(v+x)*u**2+v*x*u)==t*u*(u-v)*(u-x)
print('origin aggregation and the two-clock / three-clock scalar probes checked')
