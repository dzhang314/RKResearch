#!/usr/bin/env python3
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import prod
import sys

direct = sys.argv[1] == 'direct'
pairs = [(p,q) for p in range(1,6) for q in range(1,6) if min(p,q) <= 4]
if direct:
    groups = []
    for mask in product(range(3), repeat=9):
        groups.append((mask.count(0),mask.count(2),mask.count(1)))
    values = [min(m for a,b,m in groups if a<=p-1 and b<=q-1) for p,q in pairs]
else:
    values = [min(9-a-b for a in range(p) for b in range(q)) for p,q in pairs]
assert values == [11-p-q for p,q in pairs] and min(values)==2

def det(mat):
    n = len(mat)
    if direct:
        return sum((-1)**sum(s[i]>s[j] for i in range(n) for j in range(i+1,n))
                   * prod(mat[i][s[i]] for i in range(n))
                   for s in permutations(range(n)))
    if not n:
        return Q(1)
    return sum((-1)**j*a*det([r[:j]+r[j+1:] for r in mat[1:]])
               for j,a in enumerate(mat[0]))

N=0
for v in combinations(map(Q,[-8,-4,-3,0,1,5,12]),4):
    if direct:
        # Obtain the signed coefficients by exact cofactors of the first three moment rows.
        mat = [[w**j for w in v] for j in range(3)]
        d = [(-1)**(i+3)*det([r[:i]+r[i+1:] for r in mat]) for i in range(4)]
        lead = sum(w**3*r for w,r in zip(v,d))
        d = [x/lead for x in d]
    else:
        d = [1/prod(x-y for y in v if y!=x) for x in v]
    assert all(d)
    assert [sum(w**j*r for w,r in zip(v,d)) for j in range(4)] == [0,0,0,1]
    assert sum(w**2*r*w for w,r in zip(v,d))==1
    N+=1
M=0
for w in combinations(map(Q,[-8,-4,-3,1,5,12]),3):
    expected = det([[x**j for j in range(1,4)] for x in w])
    assert expected == prod(w)*prod(w[j]-w[i] for i in range(3) for j in range(i+1,3)) != 0
    M+=1
print(f'{len(pairs)} ordered first-detection positions; at least {min(values)} common-live proper labels between.')
print(f'{N} signed four-amplitude kernels and {M} nonzero-power Vandermonde checks.')
