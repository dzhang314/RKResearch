#!/usr/bin/env python3
"""Exact scalar receipts for the fourth overlap position."""
from fractions import Fraction as Q

def main():
    # Monic degree-three Gaussian hull on [0,1] for x dx.
    k=(Q(-4,35),Q(6,7),Q(-12,7),Q(1))
    moments=tuple(sum(a*Q(1,i+j+2) for i,a in enumerate(k)) for j in range(3))
    assert moments==(0,0,0)
    # The two affine trace equations at j=0,1 have solution
    # (C,D)=(alpha,-1); scalar cancellation is also Lean-checked.
    for alpha in (Q(2,7), Q(-3,5), Q(11,8)):
        for j in range(4):
            C,D=alpha,Q(-1)
            assert alpha*(1-(j+2)*D)==(j+3)*C
    print('three exact Gaussian moments; affine trace scalar replay PASS')

if __name__=='__main__': main()
