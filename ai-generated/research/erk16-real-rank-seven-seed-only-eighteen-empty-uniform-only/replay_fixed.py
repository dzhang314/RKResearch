"""Fixed Lobatto checks for the actual three-live seed-only sextic."""
from fractions import Fraction as F
from itertools import combinations
def verify(p):
    p7=[F(-1,1430),F(7,286),F(-7,26),F(35,26),F(-7,2),F(49,10),F(-7,2),F(1)]
    p7=[v.numerator*pow(v.denominator,-1,p)%p for v in p7]
    def ev(P,x):
        z=0
        for a in reversed(P):z=(z*x+a)%p
        return z
    rr=[a for a in range(p) if ev(p7,a)==0]
    assert len(rr)==7 and 0 not in rr and 1 not in rr
    def I(xs,a,k):
        P=[1]
        for x in xs:
            Q=[0]*(len(P)+1)
            for j,b in enumerate(P):Q[j]=(Q[j]-x*b)%p; Q[j+1]=(Q[j+1]+b)%p
            P=Q
        return sum(c*pow(a,j+k+1,p)*pow(j+k+1,-1,p) for j,c in enumerate(P))%p
    ns=nl=0
    for S in combinations(rr,5):
        for a in rr:
            if a not in S:
                assert I([0,*S],a,0)
                ns+=1
    for a in rr:
        assert I([x for x in rr if x!=a],a,1)
        nl+=1
    assert (ns,nl)==(42,7)
    print(p,ns,nl,"nonzero")
for p in (1033,100483):verify(p)
