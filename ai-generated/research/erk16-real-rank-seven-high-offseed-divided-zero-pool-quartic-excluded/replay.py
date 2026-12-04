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
    def right(J,b,j):
        return (left(J,1,j)-left(J,b,j)-left(J,1,j+1)+left(J,b,j+1))%p
    P=1
    n=0
    for S in combinations(roots,4):
        J=hull(S)
        for a,b in permutations([r for r in roots if r not in S],2):
            L1=left(J,a,1);L2=left(J,a,2);R0=right(J,b,0);R1=right(J,b,1)
            T=(L1*R1-L2*R0)%p
            assert T,(p,S,a,b)
            P=P*T%p
            n+=1
    assert n==210
    assert P == {1033:640,100483:37632}[p]
    print(p,n,P,'nonzero quartic left/right minors')
