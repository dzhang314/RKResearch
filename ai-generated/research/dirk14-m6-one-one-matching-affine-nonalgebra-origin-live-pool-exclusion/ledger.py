#!/usr/bin/env python3
from fractions import Fraction as F
from itertools import combinations,product
from sys import argv
assert len(argv)==2 and argv[1] in ("fast","direct")
direct=argv[1]=="direct"
N=0
for beta,B1,B2,v,k in product((F(1,56),),(F(1,2),F(-2,3)),(F(3,5),F(-1,7)),
                              (F(10,11),F(-7,2)),(F(-1,5),F(3,8))):
    B0=beta+B1**2/B2
    br=B1/v; bp=B0-br
    hr=B2/(k*v); hp=B1/k-hr
    if direct:
        # Use a literal nonalgebra three-tap raw fixture and the original equations.
        w=F(14,15)
        d=(v-w,w,-v)
        rawb=[bp+d[0],br+d[1],d[2]]
        rawq=[hp+2*d[0],hr+2*d[1],2*d[2]]
        def proj(a):return [a[i]-a[2]*d[i]/d[2] for i in (0,1)]
        assert proj(rawb)==[bp,br] and proj(rawq)==[hp,hr]
        assert sum(rawb)==B0 and sum(x*y for x,y in zip(rawb,(0,v,w)))==B1
        assert sum(rawq)==B1/k and sum(x*y for x,y in zip(rawq,(0,v,w)))==B2/k
    assert hp-bp*hr/br == -beta*B2/(k*B1)!=0
    assert hr/br==B2/(k*B1)!=0
    N+=1
count=0
for j in (1,2,3):
    # All possible extremes of non-disjoint (overlapping) proper marked intervals.
    for f,e in combinations(range(1,16),2):
        if 16-f<=7:
            assert f>=9 and e>=10
            for s in range(j):
                degree=6-j+s
                assert 3<=degree<=5 and 1+s+(3-j)<=3
            count+=1
print("true nonzero origin-pool projection and far pure fixtures",N)
print("overlapping extreme interval/degree cases",count,"(including all common-root counts 1,2,3)")
