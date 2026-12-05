import sys
from fractions import Fraction as F
from itertools import combinations, permutations
from math import comb, prod

mode=sys.argv[1]
assert mode in ("standard","direct")
def hull(roots,p):
    if mode=="standard":
        q=[1]
        for t in roots:
            w=[0]*(len(q)+1)
            for i,v in enumerate(q):
                w[i]=(w[i]-t*v)%p
                w[i+1]=(w[i+1]+v)%p
            q=w
        return q
    n=len(roots)
    return [(-1)**(n-i)*sum(prod(rs) for rs in combinations(roots,n-i))%p
            for i in range(n+1)]

def primitive(q,t,k,p):
    if mode=="standard":
        return sum(v*pow(i+k+1,-1,p)*pow(t,i+k+1,p) for i,v in enumerate(q))%p
    z=0
    for i in reversed(range(len(q))):
        z=(z*t+q[i]*pow(i+k+1,-1,p))%p
    return z*pow(t,k+1,p)%p

coef=[(-1)**(7-i)*comb(7,i)*comb(7+i,i) for i in range(8)]
for p,expected in ((643,(428,136)),(673,(537,421))):
    assert p>7 and all(p%i for i in range(2,int(p**0.5)+1)) and coef[-1]%p
    roots=[a for a in range(p) if sum(v*pow(a,i,p) for i,v in enumerate(coef))%p==0]
    assert len(roots)==7 and all(t not in (0,1) for t in roots)
    assert hull(roots,p)==[v*pow(coef[-1],-1,p)%p for v in coef]
    u=v=1
    n1=n2=0
    for a,b in permutations(roots,2):
        rem=[r for r in roots if r not in (a,b)]
        q=hull(rem,p)
        assert all(sum(z*pow(t,i,p) for i,z in enumerate(q))%p for t in (0,a,b))
        u=u*primitive(q,a,1,p)%p
        n1+=1
        for t in rem:
            v=v*(16*primitive(q,t,0,p)-t*q[0])%p
            n2+=1
    assert (n1,n2)==(42,210) and (u,v)==expected and u*v%p
    print(f"split prime {p}: 42 complementary-quintic X-primitive norm {u}, 210 fourth-Radau norm {v}")
U=[F(-4,35),F(6,7),F(-12,7),F(1)]
assert all(sum(v/F(i+j+2) for i,v in enumerate(U))==0 for j in range(3))
assert sum(v/F(i+1) for i,v in enumerate(U))==U[0]/16
print("Exact normalized monic Radau cubic and primitive ratio 1/16 checked.")
