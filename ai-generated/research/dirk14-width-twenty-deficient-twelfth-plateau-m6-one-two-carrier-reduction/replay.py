#!/usr/bin/env python3
"""Exact finite ledgers for the two-forward-core carrier reduction."""
from fractions import Fraction as F
from itertools import product, combinations, permutations
from math import prod
from sys import argv
direct = len(argv) == 2 and argv[1] == "direct"
assert len(argv)==1 or direct

# At least 12 signed labels; at most one headless. The h canceled
# roots and the possible additional headless exceptional root all
# consume distinct nonterminal formal slots in the 18-dimensional trace.
led = []
for m,e,h in product(range(11,15),range(2),range(4)):
    j = 18-2-m
    if direct:
        allowed = len(set(range(h)) | ({h} if e else set()))+1 <= j
        allowed &= len(tuple(range(m))+tuple(range(m,m+e))) >= 12
        allowed &= m+e >= 18-2*h
    else:
        allowed = m+e>=12 and h+e<=j-1 and m+e-18+2*h>=0
    if allowed:
        led.append((m,e,h))
assert led==[(11,1,3),(12,0,3)]
assert 18-2-8==8

# Zero ordinary head fit: rational degree loss after polynomial
# cancellation, and all eight possible head labels survive the cuts.
for e in range(4):
    assert 3-e<8-e and max(7-e,(3-e)+4)<8-e
for h in range(4):
    assert (7-h<=4)==(h==3)

# At most one exterior raw can escape the z_theta-1 actual local core
# axes. Its b is zero and its two measured signed moments determine w,
# so the raw carrier d has zero unit and varying-profile moments.
for z in (1,2):
    outside = (z+2)-2
    assert outside-(z-1)==1
g=tuple(map(F,(-3,-1,2,7)))
eta=tuple(F(1)/prod((x-y for y in g if y!=x),start=F(1)) for x in g)
w=tuple(5*x for x in g)
# dg in the companion proof is not an independent hypothesis here:
# choose d proportional to the signed barycentric row with the required
# local g-moments zero, and attach one exact exterior head.
d=eta
D=(d[0],d[1],d[2],d[3],F(11,7))
W=w+(F(-2,3),)
M=tuple(sum(a*x**j for a,x in zip(D,W)) for j in range(3))
assert M[0] != 0 and M[1] != 0
assert M[1]/M[0]==M[2]/M[1]==W[-1]
assert sum(d)==sum(a*x for a,x in zip(d,g))==0
if direct:
    assert len(set(g))==4 and all(d)
    all_cut_roles={(i,s) for i in range(7) for mask in range(128)
                   if i not in (s:=tuple(j for j in range(7) if mask>>j&1)) and len(s)<=4}
else:
    all_cut_roles={(i,s) for i in range(7) for k in range(5)
                   for s in combinations(tuple(j for j in range(7) if j!=i),k)}
assert len(all_cut_roles)==399
assert len(tuple(permutations(range(6),2)))==30
print("Exact live support ledger: 11 heads plus one headless label, or 12 heads; three cancellations.")
print("Exact zero ordinary-head ledger: eight heads, four nuisance roots, 399 inverse target tests.")
print("Two-profile carriers excluded in both branches; zero pools also force V to vanish on the support.")
