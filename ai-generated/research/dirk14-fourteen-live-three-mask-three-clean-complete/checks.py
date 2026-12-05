import sys
from itertools import combinations
from math import comb,prod,isqrt

mode=sys.argv[1]
assert mode in ("standard","direct")
def hull(roots,p):
    if mode=="standard":
        q=[1]
        for t in roots:
            z=[0]*(len(q)+1)
            for i,v in enumerate(q):
                z[i]=(z[i]-t*v)%p
                z[i+1]=(z[i+1]+v)%p
            q=z
        return q
    n=len(roots)
    return [(-1)**(n-i)*sum(prod(a) for a in combinations(roots,n-i))%p
            for i in range(n+1)]

def primitive(q,t,p):
    if mode=="standard":
        return sum(v*pow(i+2,-1,p)*pow(t,i+2,p) for i,v in enumerate(q))%p
    z=0
    for i in reversed(range(len(q))):
        z=(t*z+q[i]*pow(i+2,-1,p))%p
    return t*t*z%p

c=[(-1)**(7-i)*comb(7,i)*comb(7+i,i) for i in range(8)]
for p,want in ((643,189),(673,312)):
    assert all(p%j for j in range(2,isqrt(p)+1)) and c[-1]%p and p>7
    roots=[t for t in range(p) if sum(v*pow(t,i,p) for i,v in enumerate(c))%p==0]
    assert len(roots)==7 and all(t not in (0,1) for t in roots)
    assert hull(roots,p)==[v*pow(c[-1],-1,p)%p for v in c]
    N=count=1
    count=0
    for S in combinations(roots,3):
        q=hull([r for r in roots if r not in S],p)
        for a in S:
            N=N*primitive(q,a,p)%p
            count+=1
    assert count==105 and N==want and N
    print(f"Split prime {p}: 105 complementary-quartic weighted primitive factors, product {N}.")
