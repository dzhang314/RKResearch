#!/usr/bin/env python3
from itertools import combinations, islice
from math import prod
p = 181
roots = [52,81,91,101,130]
D = [-1,20,-120,300,-330,132]

def ev(poly, x):
    return sum(a*pow(x,i,p) for i,a in enumerate(poly)) % p

def product_for(choices):
    poly = [1]
    for a in choices:
        poly = [(b-a*c) % p for b,c in zip([0]+poly,poly+[0])]
    return poly

assert all(p%d for d in range(2,14)) and D[-1]%p
assert all(ev(D,a)==0 for a in roots) and len(set([0,1]+roots))==7
values = []
for degree in range(1,5):
    for P_roots in combinations([0]+roots, degree):
        P = product_for(P_roots)
        k = 0 if 0 in P_roots else 1
        for a in [1]+[a for a in roots if a not in P_roots]:
            values.append(sum(c*pow(a,i+k+1,p)*pow(i+k+1,-1,p)
                              for i,c in enumerate(P)) % p)
assert len(values)==206 and all(values) and prod(values)%p==18
print("206 nonzero terminal-factor moments; product 18 modulo 181.")
