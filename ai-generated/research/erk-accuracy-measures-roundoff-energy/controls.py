#!/usr/bin/env python3
"""Exact implementation-order and joint-limit counterexamples."""
from stochastic import *
def dot_perm():
    q=8;z=Q(-1);u=pow2(-q)
    for k in (q+2,q+10,q+30):
        M=Q(1<<k);A=[[],[0],[0,0]]
        X=(A,[M,-M,Q(1)]);Y=(A,[M,Q(1),-M])
        good,_=enumerate_small(X,z,q);bad,_=enumerate_small(Y,z,q)
        assert good==0
        # x in [1,2) consists of all q-bit mantissas. The first large sum
        # has gap ulp(Mx)=M*2^(1-q); its residual x is below that gap.
        gap=M*pow2(1-q);truth=sum((gap/Q(j,1<<(q-1))-1)/(u*u)for j in range(1<<(q-1),1<<q))/(1<<(q-1))
        assert bad==truth
        print('dot permutation','q',q,'k',k,'same sumB',str(2*M+1),'good expected energy',str(good),'bad expected energy',float(bad))
def small_z():
    T=([[],[Q(1,2)]],[Q(0),Q(1)])
    q=7;u=pow2(-q);last=None
    for k in (1,3,5,7,9,11,13,15):
        z=-pow2(-k)
        v,n=enumerate_small(T,z,q);ideal=(1+z/2)**2
        assert v<=abs(z)/u
        print('midpoint','q',q,'z',str(z),'SR',float(v),'relative envelope',float(ideal))
    # A common stable finite test is exactly representable for every mantissa.
    for q in (4,8,12):
        v,_=enumerate_small(T,Q(-1),q);assert v==0
    print('midpoint z=-1: exact stochastic arithmetic for every enumerated q-bit mantissa at q=4,8,12, despite positive relative-noise envelope 1/4')
if __name__=='__main__':dot_perm();small_z()
