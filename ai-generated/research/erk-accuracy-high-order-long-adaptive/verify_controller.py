"""Exact independent controller checks, including ties and clamps."""
from controller import *
import random
R=random.Random(20261206)
for p in (5,6,9,10,11,12):
 m=2*(p+1)
 for h in (1,2,3,5,17,1024,2**20):
  # Exact ties on every chosen interior half-integer cell.
  for n in (0,1,2,h//2,h,2*h,5*h-1):
   r=Q(5*(2*n+1),9*h)**m
   # Exact expected controller factor including clipping.
   x=min(Q(5*h),max(Q(h,5),Q(2*n+1,2)))
   assert next_ticks(h,1,r,p)==max(1,round_even(x))
 for _ in range(200):
  h=R.randrange(1,2**20+1);r=Q(R.randrange(1,10**6),R.randrange(1,10**6))
  n=next_ticks(h,1,r,p)
  # Independent 512-bit numerical comparison except exact ties.
  with G.context(precision=512):
   x=G.mpfr(Q(9*h,10))*G.rootn(G.mpfr(r),m)
   x=max(G.mpfr(Q(h,5)),min(G.mpfr(5*h),x))
   assert n==max(1,int(G.rint(x)))
assert err2((Q(1),Q(2)),(Q(1,3),Q(2,3)),(Q(2,3),Q(4,3)),9,2)==0
print('Exact tie/clamp and 1200 independent high-precision controller checks passed.')
