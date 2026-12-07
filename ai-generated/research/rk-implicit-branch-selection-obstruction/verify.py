#!/usr/bin/env python3
"""Exact finite-jet branch-selection counterexample and MPFR endpoint checks."""
from fractions import Fraction as Q
from math import comb
import json,gmpy2 as G
def smoother(k):
    n=2*k+1;c=[0]*(n+1)
    for i in range(k+1,n+1):
        for j in range(n-i+1):c[i+j]+=comb(n,i)*comb(n-i,j)*(-1)**j
    return c
def shift(c,a):
    return [sum(c[j]*comb(j,i)*a**(j-i)for j in range(i,len(c)))for i in range(len(c))]
def jet(c,x,d):
    return sum(c[j]*comb(j,d)*x**(j-d)for j in range(d,len(c)))
def slopebound(c,r):
    return sum(i*abs(c[i])*r**(i-1)for i in range(1,len(c)))/2
def v(c,x):
    return sum(a*x**i for i,a in enumerate(c))
def main():
    jets=0;cases=0;box=0;native=0;smallest=Q(1)
    for k in range(1,21):
        c=smoother(k)
        for i in range(k+1):
            assert jet(c,Q(0),i)==0
            assert jet(c,Q(1),i)==int(i==0)
            jets+=2
        for m in (-40,-9,0,9,40):
            L=Q(2)**m;f=[2*L*Q(a)/L**i for i,a in enumerate(c)]
            assert v(f,Q(0))==0 and v(f,L)==2*L
            for d in range(1,k+1):
                assert jet(f,Q(0),d)==jet(f,L,d)==0
            # Stage residual jets match constant 2L at L through k.
            R=[-a/2 for a in f];R[1]+=1
            for d in range(k+1):assert jet(R,L,d)==int(d==1)
            # Zero analytic branch regular all h, exact dyadic certificates
            # for both zero branch (full h interval) and final remote root.
            for h in (Q(0),Q(1,8),Q(1,2),Q(1)):
                assert -h*v(f,Q(0))/2==0
                assert 1-h*jet(f,Q(0),1)/2==1
            for root in (Q(0),L):
                cc=shift(f,root);r=L/2
                while slopebound(cc,r)>Q(1,4):r/=2
                assert r>0 and slopebound(cc,r)<=Q(1,4)
                smallest=min(smallest,r/L);box+=1
            # Native endpoint evaluation in the binomial basis. Inputs are
            # exactly dyadic and every surviving endpoint product exact.
            for bits in (2,11,24,53,113):
                with G.context(precision=bits,round=G.RoundToNearest):
                    F=G.mpfr;n=2*k+1;y=F(str(L.numerator))/F(str(L.denominator))
                    for z in (F(0),y):
                        t=z/y;S=sum((F(comb(n,i))*t**i*(1-t)**(n-i)for i in range(k+1,n+1)),F(0))
                        kv=2*y*S;r=z-kv/2
                        assert r==0 and kv==2*z
                        native+=1
            cases+=1
    print(json.dumps(dict(k_values=20,endpoint_flat_jet_checks=jets,scaled_problems=cases,uniform_contraction_boxes=box,
                          minimum_relative_radius=str(smallest),native_exact_endpoint_steps=native),sort_keys=True))
if __name__=='__main__':main()
