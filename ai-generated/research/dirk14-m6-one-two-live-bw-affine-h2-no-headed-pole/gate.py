#!/usr/bin/env python3
"""Small exact fixtures for the real structural no-headed-pole proof."""
from sys import argv
from fractions import Fraction as Q
from math import prod
assert argv[1:] in ([],["direct"])
direct=bool(argv[1:])

def mul(a,b):
    z=[Q(0)]*(len(a)+len(b)-1)
    for i,u in enumerate(a):
        for j,v in enumerate(b):z[i+j]+=u*v
    return z
def hull(rr):
    z=[Q(1)]
    for t in rr:z=mul(z,[-t,1])
    return z
def ev(a,x):
    z=Q(0)
    for t in reversed(a):z=z*x+t
    return z
def dx(a):return [i*a[i] for i in range(1,len(a))]
assert max(2+7,1+5+4,2*5)==10 and 13-1>10

sgn=0
for b,c in [(Q(4,3),Q(-7,4)),(Q(-4,3),Q(5,3)),(Q(1,2),Q(0)),(Q(0),Q(-5,2))]:
    x,y=Q(2,7),Q(-3,5)
    if not direct:
        m0=b+c;m1=b*x+c*y;m2=b*x*x+c*y*y
        R=m0*m2-m1*m1
    else:
        # Independent Gram determinant via the two vectors (1,x),(1,y).
        G=[[sum(k*x2**(i+j) for k,x2 in ((b,x),(c,y))) for j in range(2)] for i in range(2)]
        R=G[0][0]*G[1][1]-G[0][1]*G[1][0]
    assert R==b*c*(x-y)**2
    assert (R==0)==(b==0 or c==0)
    sgn+=1

cnt=0
heads=[Q(j,19) for j in range(2,15)]
K=hull(heads);Kp=dx(K);f=hull(Q(-j,17) for j in range(1,6))
for p,a,M in [(Q(0),Q(3,8),Q(-1,2)),(Q(1),Q(-1,3),Q(7,9)),
              (Q(-5,7),Q(2,5),Q(3,11)),(Q(17,19),Q(-2,7),Q(-3,11))]:
    assert p not in heads and ev(f,p)!=0 and a*M!=0
    if direct:
        def den(t):return prod(t-y for y in heads if y!=t)
        value=prod(p-t for t in heads)
        assert sum(prod((p-y)/(t-y) for y in heads if y!=t) for t in heads)==1
    else:
        def den(t):return ev(Kp,t)
        value=ev(K,p)
        assert all(sum(t**j/den(t) for t in heads)==0 for j in range(12))
    assert value!=0 and all(den(t) for t in heads)
    for H in ([Q(1)],[Q(0),Q(1)],[Q(-2,5),Q(1,8),Q(3,7)]):
        lhs=sum(M*ev(f,t)**2*ev(H,t)/(a*(t-p)*den(t)) for t in heads)
        rhs=-M*ev(f,p)**2*ev(H,p)/(a*value)
        assert lhs==rhs
        cnt+=1
print("True square model degree 10 versus 12 nonpole heads; signed two-class Gram cases:",sgn)
print("Virtual-pole Cauchy identities with exact nonzero denominator:",cnt)
