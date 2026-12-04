from fractions import Fraction as F
from itertools import combinations,permutations
from math import comb,isqrt
L8=[(-1)**j*comb(8,j)*comb(8+j,j) for j in range(9)]
p7=[F((j+1)*L8[j+1],8*L8[8]) for j in range(8)]
for p in (1033,100483):
    assert all(p%x for x in range(2,isqrt(p)+1))
    B=[x.numerator*pow(x.denominator,-1,p)%p for x in p7]
    def ev(P,x):
        b=0
        for a in reversed(P): b=(x*b+a)%p
        return b
    roots=[x for x in range(p) if ev(B,x)==0]
    assert len(roots)==7 and 0 not in roots and 1 not in roots
    def hull(S):
        L=[1]
        for a in S:
            m=[0]*(len(L)+1)
            for j,x in enumerate(L):
                m[j]=(m[j]-a*x)%p
                m[j+1]=(m[j+1]+x)%p
            L=m
        return L
    def left(J,a,j):
        return sum(c*pow(a,k+j+1,p)*pow(k+j+1,-1,p) for k,c in enumerate(J))%p
    out=[]
    wanted={1033:[81,415,512,970,972],100483:[74100,39039,21550,66181,44280,53876]}[p]
    for d in range(1 if p==1033 else 0,6):
        P=1;n=0
        for S in combinations(roots,d):
            J=hull(S)
            for xi,a in permutations([r for r in roots if r not in S],2):
                T=(left(J,a,2)-xi*left(J,a,1))%p
                assert T,(p,d,S,xi,a)
                P=P*T%p
                n+=1
        assert n==comb(7,d)*(7-d)*(6-d)
        out.append((n,P))
    assert [product for n,product in out]==wanted
    print(p,'counts and nonzero masked-left products:',out)
