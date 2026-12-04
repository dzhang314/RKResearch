from itertools import permutations, product
from math import comb, isqrt
import sys

mode,=sys.argv[1:]
assert mode in ("standard","direct")
p=643 if mode=="standard" else 673
L=[(-1)**j*comb(7,j)*comb(7+j,j) for j in range(8)]
assert all(p%j for j in range(2,isqrt(p)+1)) and L[-1]%p and 6%p
ev=lambda f,z:sum(a*pow(z,j,p) for j,a in enumerate(f))%p
roots=[z for z in range(p) if ev(L,z)==0]
assert len(roots)==7 and 0 not in roots
assert all(ev([j*L[j] for j in range(1,8)],z) for z in roots)
assert sum(1 for a,b in permutations(roots,2) if ((3*b-a)*a*a)%p)==42
assert [i for i in product((1,2),repeat=4) if sum(i)==5 and sum(i[:2])==2]==[
    (1,1,1,2),(1,1,2,1)]
print("all 42 ordered Gaussian primitive ratios are nonzero; both late double placements accounted for")
