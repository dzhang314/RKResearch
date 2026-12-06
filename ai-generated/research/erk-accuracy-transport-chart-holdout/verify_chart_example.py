#!/usr/bin/env python3
"""Exact opposite finite-step errors under two smooth global shear charts."""
from fractions import Fraction as Q
S=([Q(0),Q(1,2),Q(1,2),Q(1)],[Q(1,6),Q(1,3),Q(1,3),Q(1,6)])
T=([Q(0),Q(1,3),Q(2,3),Q(1)],[Q(1,8),Q(3,8),Q(3,8),Q(1,8)])
def e(R,n):return sum(b*c**n for b,c in zip(R[1],R[0]))-Q(1,n+1)
assert all(e(R,n)==0 for R in (S,T)for n in range(4))
assert (e(S,4),e(S,6),e(T,4),e(T,6))==(Q(1,120),Q(23,672),Q(1,270),Q(53,3402))
a=e(S,6)/e(S,4);b=e(T,6)/e(T,4)
assert(a,b)==(Q(115,28),Q(265,63))
assert(e(S,6)-a*e(S,4),e(T,6)-a*e(T,4))==(0,Q(5,13608))
assert(e(S,6)-b*e(S,4),e(T,6)-b*e(T,4))==(-Q(5,6048),0)
print('Exact shear chart reversal: classical 0 vs 5/13608; classical -5/6048 vs 0.')
