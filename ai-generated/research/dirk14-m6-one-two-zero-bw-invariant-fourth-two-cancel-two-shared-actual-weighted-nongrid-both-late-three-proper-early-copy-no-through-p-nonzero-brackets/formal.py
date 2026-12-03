#!/usr/bin/env python3
"""Exact support budget and algebraic pi double-root guard."""
from itertools import permutations,product
from sys import argv
assert argv[1:] in ([],['direct'])
A=({1,2},{0,1,2},{0,1}) # U-exponents at each V-degree
M=[[set() for _ in range(4)] for q in range(4)]
for i in range(4):
    for k in range(3):M[i][i%2+k]=A[2-k]
if argv[1:]:
    out=[{0}]+[set() for _ in range(15)]
    for h in range(1,16):
        v=[j for j in range(4) if h>>j&1]
        for j in v:out[h].update(x+y for x in M[len(v)-1][j] for y in out[h^(1<<j)])
    s=out[-1]
else:
    s={sum(q) for perm in permutations(range(4)) for q in product(*(M[i][j] for i,j in enumerate(perm)))}
assert min(s)>=0 and max(s)==7
from flint import fmpq_mpoly_ctx
C=fmpq_mpoly_ctx.get(('r','v','w','z'));r,v,w,z=C.gens()
P=lambda u,s,z:-3*z*z+5*(u+s)*z-10*u*s
assert P(r,v,z)-P(r,w,z)==(v-w)*(5*z-10*r)
assert P(r,v,2*r)==-2*r*r
print("Exact paired polynomial pivot lemma and degree-seven padded support verified.")

