"""Fixed Gaussian right ports when the unit offseed pool cancels."""
from itertools import combinations
from math import comb,lcm
from flint import fmpz,fmpz_mod_poly_ctx,fq_default_ctx,fq_default_poly_ctx
p=4001
assert fmpz(p).is_prime()
R=fmpz_mod_poly_ctx(p)
L=R([(-1)**k*comb(8,k)*comb(8+k,k) for k in range(9)])
_,fac=L.factor()
assert all(e==1 for _,e in fac)
F=fq_default_ctx(p,lcm(*(f.degree() for f,e in fac)))
FP=fq_default_poly_ctx(F)
rr=[r for r,m in FP([int(v) for v in L.coeffs()]).roots() if m==1]
assert len(rr)==8 and all(a!=0 and a!=1 for a in rr)
prod=F.one()
n=0
for ids in combinations(range(8),4):
    for j,b in enumerate(rr):
        if j in ids:continue
        Q=FP.one()
        for k in ids:
            Q*=FP([1-rr[k],b-1])
        prod*=sum((v*pow(k+2,-1,p) for k,v in enumerate(Q.coeffs())),F.zero())
        n+=1
rem=prod.to_list()
assert n==280 and rem and all(not c for c in rem[1:])
assert int(rem[0])!=0
print(p, n, int(rem[0]), 'nonzero fixed Gaussian right product')
