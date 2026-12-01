#!/usr/bin/env python3
"""Exact local shear, primitive and opposite-rank guards for the off-mask proof."""
from fractions import Fraction as F
from itertools import combinations,product
from sys import argv
assert len(argv)==2 and argv[1] in ("fast","direct")
direct=argv[1]=="direct"
tests=0
for u,v,w0,beta,B2,k in product((F(0),F(2,3),F(-5,4)),(F(-1),F(7,9)),(F(3,2),),
                               (F(1,56),),(F(-3,8),F(2,5)),(F(-4,3),F(1,7))):
    assert len({u,v,w0})==3
    d=(v-w0,w0-u,u-v)
    bp=beta*v/(v-u)
    br=-beta*u/(v-u)
    qr=B2/(k*(v-u))
    if direct:
        g=F(11,13)
        raw=[bp+g*d[0],br+g*d[1],g*d[2]]
        z=F(-3,11)
        rb=[-qr+z*d[0],qr+z*d[1],z*d[2]]
        assert sum(raw)==beta and sum(x*y for x,y in zip(raw,(u,v,w0)))==0
        assert sum(rb)==0 and sum(x*y for x,y in zip(rb,(u,v,w0)))==B2/k
        proj=lambda s:[s[i]-s[2]*d[i]/d[2] for i in (0,1)]
        assert proj(raw)==[bp,br] and proj(rb)==[-qr,qr]
    if u:
        assert br and qr and (v-u)
        assert -qr-bp*qr/br == -beta*qr/br!=0
    else:
        assert br==0 and bp==beta and qr and -qr+qr==0
    tests+=1
for t in (F(-2,3),F(1,7),F(1),F(8,3)):
    ds=[]
    for k in (1,2):
        it=t**(k+2)/F(k+2)
        ds.append(it/(t*t**k))
    assert ds==[t/3,t/4] and ds[0]!=ds[1]
ranks=list(combinations(range(1,16),2))
assert len(ranks)==105 and all(not(g<=7 and 16-f<=7) for f,g in ranks)
print("actual signed rank-one projection/shear samples",tests,"proper nonzero clock two primitive checks")
print("all true opposite intermediate repeat positions checked",len(ranks))
