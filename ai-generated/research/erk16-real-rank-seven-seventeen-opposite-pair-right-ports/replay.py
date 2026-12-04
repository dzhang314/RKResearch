from flint import fmpq, fmpq_mat, fmpz, fmpz_mod_poly_ctx, fq_default_ctx, fq_default_poly_ctx
from itertools import combinations
from math import lcm
def mom(k):return fmpq(2,(k+1)*(k+2)*(k+3))
M=fmpq_mat([[mom(i+j) for j in range(7)] for i in range(7)])
Y=fmpq_mat([[-mom(i+7)]for i in range(7)])
vals=M.solve(Y)
P=[vals[i,0] for i in range(7)]+[fmpq(1)]
print('squared endpoint polynomial',P)
def replay(p,want):
    assert fmpz(p).is_prime()
    R=fmpz_mod_poly_ctx(p)
    Q=R([int(x.p)*pow(int(x.q),-1,p)%p for x in P])
    _,A=Q.factor()
    assert all(e==1 for _,e in A)
    K=fq_default_ctx(p,lcm(*(q.degree() for q,e in A)))
    C=fq_default_poly_ctx(K)
    rr=[r for r,b in C([int(c) for c in Q.coeffs()]).roots() if b==1]
    assert len(rr)==7 and all(x!=0 and x!=1 for x in rr)
    z=K.one();cnt=0
    for S in combinations(range(7),5):
        for j,r in enumerate(rr):
            if j in S:continue
            P0=C.one()
            for i in S:P0*=C([1-rr[i],r-1])
            z*=sum((v*pow(k+2,-1,p) for k,v in enumerate(P0.coeffs())),K.zero())
            cnt+=1
    res=z.to_list()
    assert all(not v for v in res[1:]) and cnt==42
    assert res and int(res[0])==want
    print(p,cnt,int(res[0]),'nonzero squared-endpoint right product')

for p,w in ((1033,988),(100483,98132)):replay(p,w)
