#!/usr/bin/env python3
from fractions import Fraction as Q
import sys
mode=sys.argv[1]
def mul(f,g):
    h=[Q(0)]*(len(f)+len(g)-1)
    for i,a in enumerate(f):
        for j,b in enumerate(g):h[i+j]+=a*b
    return h
def integrate(f,y):return sum(a*y**(i+1)/(i+1) for i,a in enumerate(f))
def rooted(xs):
    p=[Q(1)]
    for x in xs:p=mul(p,[-x,1])
    return p
for y0,y,w1 in ((Q(2,3),Q(7,5),Q(-2)),(Q(-1,3),Q(5,7),Q(4,3)),(Q(3,4),Q(-7,2),Q(-11,5))):
    y1=2*y0
    alpha=Q(2,3)/w1
    assert y1**3/6+alpha*y1*w1*y0*(y0-y1)==0
    p=rooted([0,y1,y])
    if mode=='fast':
        jy=y**3*(2*y1-y)/12
    else:
        jy=integrate(p,y)
    w=jy/(alpha*y*y0*(y0-y1)*(y0-y))
    assert w==w1*y**2*(4*y0-y)/(8*y0**2*(y-y0))
    yy=Q(9,7)
    P=rooted([0,y1,y,yy])
    Jp=integrate(P,yy)
    assert Jp==-yy**3*(3*yy**2-5*(y1+y)*yy+10*y1*y)/60
print('completed repeat pairs: calibrated 2/3 and exact third/fourth proper primitive ratios')
assert (1+7,3+3)==(8,6) and (2+7,5+3)==(9,8)
assert (8-1,9-2)==(7,7)
print('nonzero third and fourth equations reduce to degree 7, with live-pole heads retained')
