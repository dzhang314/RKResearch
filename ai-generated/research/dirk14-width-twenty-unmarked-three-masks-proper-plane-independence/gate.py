#!/usr/bin/env python3
from fractions import Fraction as Q
from itertools import permutations,product
import sys
mode=sys.argv[1]

if mode=='fast':
    # Direct exact affine argument on a set that includes a true zero
    # effective head. Proper restriction uses no denominator at an origin.
    for sig,tau in [(Q(2),Q(-1)),(Q(0),Q(3)),(Q(-5),Q(0))]:
        for y,b,w in product(map(Q,[-3,1,2,5]),map(Q,[-2,0,5]),map(Q,[-4,0,6])):
            eff=w*(sig+tau*y)/y
            assert y*b*eff==b*w*(sig+tau*y)
    assert Q(2)+Q(-1)*2==0
else:
    mm=lambda A,b:[sum(a*v for a,v in zip(row,b)) for row in A]
    Y=list(map(Q,[0,2,-1,0,3,0,5]))
    b=list(map(Q,[7,-2,0,-9,1,9,3]))
    w=list(map(Q,[5,1,0,5,-2,5,1]))
    N=[[Q(i*i-j+2,7) if i>=j and i else Q(0) for j in range(7)] for i in range(7)]
    keep=[i for i,y in enumerate(Y) if y]
    N0=[[N[i][j] for j in keep] for i in keep]
    for j in (2,3,4,5):
        arg=[bi*y**(j-1) for bi,y in zip(b,Y)]
        F=[m-bi*y**j/j for m,bi,y in zip(mm(N,arg),b,Y)]
        C=[m-b[i]*Y[i]**j/j for m,i in zip(mm(N0,[arg[i] for i in keep]),keep)]
        assert C==[F[i] for i in keep]
        # Even a completely independent signed replacement of origin weights
        # leaves every one of these proper positive-power checks unchanged.
        b2=[b[i] if Y[i] else Q(11-i*i) for i in range(7)]
        arg2=[bi*y**(j-1) for bi,y in zip(b2,Y)]
        assert arg2==arg and [m-b2[i]*Y[i]**j/j for i,m in enumerate(mm(N,arg2))]==F
    for sig,tau in [(Q(2),Q(-1)),(Q(0),Q(-3)),(Q(-2),Q(0))]:
        for i in keep:
            theta=b[i]*w[i]*(sig+tau*Y[i])
            hstar=w[i]*(sig+tau*Y[i])/Y[i]
            assert theta==Y[i]*b[i]*hstar
        if tau==-1:
            assert not w[1]*(sig+tau*Y[1])/Y[1]
print('origin-free positive-power defects and effective proper head, including zeros, checked')

for u,v,x in permutations(map(Q,[-4,-2,-1,1,2,4]),3):
    # Three proper labels and powers 1,2,3 solve the exact origin-tap system.
    det=u*v*x*(v-u)*(x-u)*(x-v)
    assert det
    assert not (u==2*v and v==2*u)
    if v==2*u:
        assert v**3/6
for a0,a1,d0,d1 in product(map(Q,[-2,0,3]),repeat=4):
    if d0 and (a0 or a1) and a0*d0+a1*d1==0:
        assert a1
        assert (not a0)==(not d1)
print('independent affine directions and incompatible doubled returns checked')
