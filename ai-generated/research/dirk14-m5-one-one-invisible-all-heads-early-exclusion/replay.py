#!/usr/bin/env python3
"""Certify the zero-first-clean all-heads-early branch over four split places."""
from itertools import permutations
from math import comb
from poly import *

try:
    from flint import nmod_poly
except ImportError:
    nmod_poly=None

EXPECTED=(1041,36,82578,101375)

def run(p,want):
    roots,beta=grid(p)
    denominators=[(1,-j) for j in range(1,8)]
    omit=[product(denominators[:j]+denominators[j+1:],p) for j in range(7)]
    res_product=1
    touched=0
    for a in roots:
        U=[sum(comb(k,j)*GP[k]*pow(a,k-j,p) for k in range(j,7))%p for j in range(7)]
        assert all(U),(p,a,"an Euler resonance would be unpaid")
        def F(x):
            s=[]
            for j in range(7):
                s=add(s,scale(omit[j],U[j]*pow(x-a,j,p),p),p)
            return s
        anchor=F(0)
        assert len(anchor)==6,(p,a,"anchor degree")
        rs,C=signed_constants(a,roots,p)
        P={r:scale(F(r),inv(r,p),p) for r in rs}
        Q={r:scale(product((P[s] for s in rs if s!=r),p),C[r],p) for r in rs}
        for r,s in permutations(rs,2):
            A,B=tap_constants(r,s,beta,p)
            E=[]
            for t in rs:
                Bt=scale(add(scale(P[r],A*(s-t),p),scale(P[s],B*(t-r),p),p),
                         inv(s-r,p),p)
                E=add(E,mul(Bt,Q[t],p),p)
            assert gcd(anchor,E,p)==[1],(p,a,r,s,"shared root")
            result=resultant(anchor,E,p)
            if nmod_poly is not None:
                ff,ee=nmod_poly(anchor,p),nmod_poly(E,p)
                assert ff.gcd(ee)==nmod_poly([1],p)
                assert int(ff.resultant(ee))==result
            assert result
            res_product=res_product*result%p
            touched+=1
    assert touched==120 and res_product==want,(p,touched,res_product)
    print(f"{p}: six nonresonant degree-five anchors and 120 nonzero signed resultants; product {res_product}.")

for p,w in zip(PRIMES,EXPECTED,strict=True):
    run(p,w)
print("Independent stdlib Euclidean polynomial, gcd and resultant checks"
      + (" agree with FLINT." if nmod_poly else "."))
