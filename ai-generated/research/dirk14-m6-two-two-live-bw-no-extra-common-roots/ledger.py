#!/usr/bin/env python3
"""Guarded degree and ordinary mass identities for the full rank-two chart."""
from fractions import Fraction as Q
from itertools import product
from sys import argv
assert len(argv)==2 and argv[1] in ("fast","direct")
direct=argv[1]=="direct"
cuts=0
for t in range(3):
    m=13-t
    for h in range(3-t):
        degf=6-t-h
        for degg in range(3-t-h):
            lim=min(9-degf,5-degg)
            # One arithmetic presentation via intersection dimensions,
            # another by the paid maximum degree of the two products.
            rank=10+6-(lim+1) if direct else max(degg+9,degf+5)+1
            assert rank==12-t-h and lim+1>=h
            assert m-rank-1==h
            for absent in range(h+1):
                supported_hull=m+degf+absent
                cap=supported_hull-15
                for degR in range(3):
                    right=degR+2*degg+h+absent
                    assert max(cap,right)<m-h
                    cuts+=1
print("All degree-guarded numerator cases",cuts)
checks=0
for u,v,w in product((-2,-1,1,3),(-1,0,1,2),(-2,1,4)):
    head=Q(u)
    weight=Q(w)
    z=Q(v)
    if direct:
        diag=(weight,head)
        gram=lambda f,g: sum(s*a*b for s,a,b in zip(diag,f,g))
        pool=gram((1,z),(1,z))
        cross=gram((1,z),(0,1))
        norm=gram((0,1),(0,1))
    else:
        # Gram matrix in the (formal clean, head) orthogonal basis,
        # 1 represented by (1,z). The head norm and B(1,w) are signed.
        pool=weight+z*z*head
        cross=z*head
        norm=head
    assert pool-cross**2/norm==weight and (head!=0)
    checks+=1
print("Signed formal/head orthogonal mass identity",checks)
