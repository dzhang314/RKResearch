"""Exact bivariate coefficient comparison for the causal three-moment determinant."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import permutations
# Entries are (r-exponent, x-exponent, rational coefficient).
rows=[[(1,0,F(1,2)),(2,0,F(1,3)),(3,0,F(1,4))],
      [(0,0,F(1)),(1,0,F(1)),(2,0,F(1))],
      [(0,1,F(1,2)),(0,2,F(1,3)),(0,3,F(1,4))]]
p=defaultdict(F)
for pi in permutations(range(3)):
    a=b=0
    c=(-1)**sum(pi[i]>pi[j] for i in range(3) for j in range(i+1,3))
    for i,j in enumerate(pi):
        k,l,v=rows[i][j]; a+=k; b+=l; c*=v
    p[a,b]+=c
assert {e:c for e,c in p.items() if c}=={(2,3):F(1,24),(3,2):-F(1,12),(4,1):F(1,24)}
print("Exact determinant = r^2*x*(x-r)^2/24.")
