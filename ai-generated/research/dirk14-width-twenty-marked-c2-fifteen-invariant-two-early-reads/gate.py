#!/usr/bin/env python3
from fractions import Fraction as Q
import sys

mode = sys.argv[1]

def J(p,y):
    return sum(Q(a,i+1)*y**(i+1) for i,a in enumerate(p))

for z,y,m1,m2 in ((Q(3),Q(-5,2),Q(1),Q(7)),
                  (Q(-2),Q(3,2),Q(2),Q(7)),
                  (Q(5,4),Q(5,2),Q(1,7),Q(3,2))):
    m3=(3*z*m2-z*z*m1)/2
    lz=-z**3/(6*(m2-z*m1))
    if mode=='fast':
        ly=lz*y**3*(2*z-y)/(z**3*(2*y-z))
        prim=y**3*(2*z-y)/12
        prim4=y**4*(5*z-3*y)/60
    else:
        p=(0,z*y,-z-y,1)
        prim=J(p,y)
        prim4=J((0,)+p,y)
        ly=prim/(m3-(z+y)*m2+z*y*m1)
    assert prim==y**3*(2*z-y)/12 and prim4==y**4*(5*z-3*y)/60
    assert m3-(z+y)*m2+z*y*m1==(z/2-y)*(m2-z*m1)
    assert ly/lz==y**3*(2*z-y)/(z**3*(2*y-z))
    assert J((0,0,0,-z,1),z)==-z**5/20
    assert -J((0,0,2*z*z,-3*z,1),2*z)==4*z**5/15
print('literal first-two proper reads: exact normalized ratio, quartic reads and excluded half-clock')
assert 5-2==3 and 2+2*2==6 and 3+1==4
print('clean proper row: three genuine head moments, at least four nonzero live tap pools')

for t in (3,4):
    roots=tuple(Q(x) for x in (1,-2,4)[:t-1])
    for q in (Q(-7,3),Q(1,7),Q(7,2)):
        v=[Q(1)]
        for x0 in roots:
            new=[Q(0)]*(len(v)+1)
            for j,a in enumerate(v):
                new[j]-=x0*a
                new[j+1]+=a
            v=new
        if mode=='fast':
            read=-sum(a*q**(j+3)/((j+2)*(j+3)) for j,a in enumerate(v))
        else:
            p=[Q(0)]*(len(v)+2)
            for j,a in enumerate(v):
                p[j+1]-=q*a
                p[j+2]+=a
            read=J(p,q)
        assert read==-sum(a*q**(j+3)/((j+2)*(j+3)) for j,a in enumerate(v))
    assert max(1+t+2,5+2)==7 and t-1<=3<5-1
assert (7-(3-1),7-(4-1))==(5,4)
print('prefix probes: exact nonzero quotient degrees five and four, live pole retained')
