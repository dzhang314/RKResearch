from itertools import combinations
from math import isqrt, prod

p = 193
assert all(p % d for d in range(2,isqrt(p)+1))
L = [1,-42,420,-1680,3150,-2772,924]
roots = [x for x in range(p) if sum(a*pow(x,i,p) for i,a in enumerate(L))%p==0]
assert roots == [37,47,51,143,147,157] and L[-1]%p
assert all((i*pow(i,-1,p))%p==1 for i in range(1,7))

out = []
for k in range(5):
    for rs in combinations(roots,k):
        coeff = [0,1]
        for r in rs:
            new = [0]*(len(coeff)+1)
            for i,a in enumerate(coeff):
                new[i]=(new[i]-r*a)%p
                new[i+1]=(new[i+1]+a)%p
            coeff=new
        for x in roots:
            if x not in rs:
                out.append(sum(a*pow(x,j+1,p)*pow(j+1,-1,p)
                               for j,a in enumerate(coeff))%p)
assert len(out)==186 and all(out) and prod(out)%p==64
print("Split 193: all 186 fixed Gauss omitted-factor primitives nonzero; product 64.")

