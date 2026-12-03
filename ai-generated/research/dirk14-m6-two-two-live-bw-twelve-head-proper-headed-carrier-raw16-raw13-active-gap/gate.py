#!/usr/bin/env python3
from fractions import Fraction as Q
from itertools import product
import sys

direct=sys.argv[1]=='direct'
def mv(A,v):return [sum(a*b for a,b in zip(r,v)) for r in A]
def K(T,z,P):
    a=mv(T,P)
    b=mv(T,[v*x for v,x in zip(P,z)])
    c=mv(T,a)
    return [x*v-w-r for x,v,w,r in zip(z,a,b,c)]
n=0
for x,u,d,g,r in product(map(Q,(-3,-2,3,4)),map(Q,(-7,2,5,9)),
                           map(Q,(-4,2,7)),map(Q,(0,3)),map(Q,(-11,5))):
    q=x*x-4*x+1
    y=-x*(x+1)/q
    if u in (0,1,x,y) or u-y==d:continue
    hw=lambda z:(6*(1-x)**2*z-x*(x+1))/(5*(x-2)*(2*x-1))
    F=Q(2)
    rx=Q(-5)
    # R_x is the deliberately signed measured ratio, not the effective one.
    D=F+g*rx
    l=-d*d*u*(u-x)/r
    gam=-l*(x-1)*(x-y)*rx/D
    assert D*l*gam!=0
    assert l*(x-1)*(x-y)+gam*g==l*(x-1)*(x-y)*F/D!=0
    for z in (Q(0),x):
        S=d/(u-y-d)
        phi=hw(z)
        if phi==y:continue
        P15=y*(y-1)*(y-x)
        P14=u*(u-1)*(u-x)
        P4=P14*(u-y)
        J14=(phi-y)*r/(u-y)
        J15=r-J14
        eps=z-phi-(phi-y)*S
        if direct:
            T=[[0,0,0],[(S*P4-d*P14)/P15,d,0],[J15/P15,J14/P14,eps]]
            P=[P15,P14,0]; clocks=[y,u,z]
            h=K(T,clocks,P)
            assert h==[0,0,0]
            P4v=[0,P4,0]
            v=K(T,clocks,P4v)[-1]
        else:
            assert (u-y-d)*S*P4==d*P4
            assert (z-y)*J15+(z-u)*J14-S*(u-y)*J14-eps*r==0
            v=(z-u-d-eps)*(u-y)*J14
        assert v==(z-u-d-eps)*(phi-y)*r
        assert J14!=0 and J15==r*(u-phi)/(u-y)
        n+=1
print(f'{n} exact signed triangular controls of the nonzero fourth coefficient and the genuine active-gap diagonal.')
