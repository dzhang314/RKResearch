#!/usr/bin/env python3
"""Independent root-product residue gate: no original replay imported."""
from fractions import Fraction as Q
from itertools import combinations
from math import comb, isqrt, prod
from functools import cache

p=1361
assert all(p%q for q in range(2,isqrt(p)+1))
D=[((-1)**(7-k)*k*comb(7,k)*comb(7+k,k))//56 for k in range(1,8)]
assert D==[1,-27,225,-825,1485,-1287,429]
center=[sum(Q(64*c*comb(i,k),2**i) for i,c in enumerate(D) if k<=i) for k in range(7)]
assert center==[-5,0,135,0,-495,0,429]
assert center[0]%3 and all(c%3==0 for c in center[1:]) and center[-1]%9

def evaluate(a,t):
    return sum(c*pow(t,i,p) for i,c in enumerate(a))%p

roots=tuple(t for t in range(p) if evaluate(D,t)==0)
assert roots==(228,425,610,752,937,1134) and all(t not in (0,1) for t in roots)
assert 429%p
def hull(xs):
    n=len(xs)
    return tuple((-1)**(n-i)*sum(prod(s) for s in combinations(xs,n-i))%p for i in range(n+1))
assert tuple(c%p for c in D)==tuple(429*c%p for c in hull(roots))

def primitive_at(a,t,k):
    return sum(c*pow(t,i+k,p)*pow(prod(range(i+1,i+k+1)),-1,p) for i,c in enumerate(a))%p

@cache
def clean_law(r):
    numerator=hull((0,)+tuple(y for y in roots if y!=r))
    h=429*evaluate(numerator,r)%p
    assert h
    kr=tuple(429*c*pow(h,-1,p)%p for c in numerator)
    assert evaluate(kr,r)==1
    g=primitive_at(kr,r,1); assert g
    return h,g

def gate(r,t):
    h,g=clean_law(r)
    a=tuple(429*c%p for c in hull((0,)+tuple(y for y in roots if y not in (r,t))))
    s=primitive_at(a,r,1)
    ss=primitive_at(a,r,2)
    assert ss==((r-t)*s-h*g)%p
    return s,ss,(ss-g*s)%p

r=roots[0]
assert clean_law(r)==(437,177)
col=[gate(r,t) for t in roots[1:]]
assert col==[(17,962,675),(1172,293,1082),(1274,903,1331),(84,556,659),(1187,1357,852)]
grid={r:[gate(r,t)[2] for t in roots if t!=r] for r in roots}
assert all(z!=0 for rr in grid.values() for z in rr)
print('Collecting r=228: (Hprime,g)',clean_law(r),'other residues',roots[1:])
print('Independent entries (JS0,J2S0,Delta0):',col)
print('Full 30 ordered residue pairs (row r, diagonal omitted):')
for r,res in grid.items(): print(r,res)
pair_product=prod(z for rr in grid.values() for z in rr)%p
assert pair_product==514
print('Product across the 30 ordered pairs:',pair_product)
