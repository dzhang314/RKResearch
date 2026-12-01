#!/usr/bin/env python3
"""Independent literal inverse two-by-two solves for the shared-clock tail."""
from fractions import Fraction as Q
from itertools import permutations,product
from sys import argv
assert len(argv)==2 and argv[1] in ("fast","direct")
direct=argv[1]=="direct"

def solve(a,b,c,d,e,f):
    t=a*d-b*c
    assert t
    return (e*d-b*f)/t,(a*f-e*c)/t

count=0
for s,v in permutations(map(Q,(-4,-2,-1,1,3,4)),2):
    for bs,bv in product(map(Q,(-3,-1,1,2)),repeat=2):
        if direct:
            A,D=solve(bs*s,bv*v,bs*s*s,bv*v*v,bv*v*v/2,bv*v**3/3)
        else:
            A=bv*v**3/(6*bs*s*(v-s))
            D=v*(2*v-3*s)/(6*(v-s))
        assert A==bv*v**3/(6*bs*s*(v-s)) and A
        assert D==v*(2*v-3*s)/(6*(v-s))
        assert A*(bs*s**3/6)==bv*v**3*s*s/(36*(v-s))
        assert A*bs*s+D*bv*v==bv*v*v/2
        assert A*bs*s*s+D*bv*v*v==bv*v**3/3
        for d_i in (Q(-2),Q(3,2)):
            if direct:
                T,U=solve(bs*s,bv*v,bs*s*s,bv*v*v,Q(0),d_i)
            else:
                T=d_i/(bs*s*(s-v))
                U=-d_i/(bv*v*(s-v))
            assert T==d_i/(bs*s*(s-v)) and U==-d_i/(bv*v*(s-v))
            assert T*bs*s+U*bv*v==0 and T*bs*s*s+U*bv*v*v==d_i
            assert T*bs*s**3/6==d_i*s*s/(6*(s-v))
        count+=1
print("Actual raw17 reflected calibration and raw16 ghost controls",count,2*count)
