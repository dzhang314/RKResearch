from fractions import Fraction as F
from itertools import combinations
from math import comb,isqrt
L8=[(-1)**j*comb(8,j)*comb(8+j,j) for j in range(9)]
p7=[F((j+1)*L8[j+1],8*L8[8]) for j in range(8)]
for p in (100483,):
    assert all(p%x for x in range(2,isqrt(p)+1))
    B=[x.numerator*pow(x.denominator,-1,p)%p for x in p7]
    def ev(P,x):
        b=0
        for a in reversed(P): b=(x*b+a)%p
        return b
    roots=[x for x in range(p) if ev(B,x)==0]
    assert len(roots)==7 and 0 not in roots and 1 not in roots
    out=[]
    for d in range(6):
        prod=1; n=0
        for S in combinations([0,*roots],d):
            poly=[1]
            for a in [*S,1]:
                result=[0]*(len(poly)+1)
                for k,v in enumerate(poly):
                    result[k]=(result[k]-a*v)%p
                    result[k+1]=(result[k+1]+v)%p
                poly=result
            for b in roots:
                if b in S: continue
                stop=-sum(v*(1-pow(b,k+1,p))*pow(k+1,-1,p) for k,v in enumerate(poly))%p
                assert stop,(p,d,S,b)
                prod=prod*stop%p
                n+=1
        assert n==7*comb(7,d) and prod
        out.append((n,prod))
    print(p,'proper right degrees 0 through 5:',out)
