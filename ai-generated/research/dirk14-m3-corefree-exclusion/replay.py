#!/usr/bin/env python3
"""Exact clean-cardinal and omitted-interior primitive checks."""
from fractions import Fraction
from itertools import combinations,permutations
from math import comb,isqrt,prod
def L(n): return [(-1)**(n-k)*comb(n,k)*comb(n+k,k) for k in range(n+1)]
H=[a+b for a,b in zip(L(7),L(6)+[0])]
D=[1,-27,225,-825,1485,-1287,429]
def hull(S):
    P=[1]
    for a in S:
        Q=[0]*(len(P)+1)
        for i,x in enumerate(P): Q[i]-=a*x; Q[i+1]+=x
        P=Q
    return P
def at(P,a): return sum(x*a**i for i,x in enumerate(P))
def J(P,a,k=0):
    by_int=sum(x*(840//(i+k+1))*a**(i+k+1) for i,x in enumerate(P))
    by_rat=sum(Fraction(x*a**(i+k+1),i+k+1) for i,x in enumerate(P))
    assert Fraction(by_int,840)==by_rat
    return by_int
for p,S,want in [(131,[4,12,27,105,120,128],(75,14)),
                 (1237,[184,435,507,731,803,1054],(27,650)),
                 (1361,[228,425,610,752,937,1134],(420,733))]:
    assert not any(p%d==0 for d in range(2,isqrt(p)+1))
    assert len(set(S))==6 and not {0,1}&set(S)
    assert [x*429%p for x in hull(S)]==[x%p for x in D]
    card=[]
    for a,b,t in permutations(S,3):
        E=hull([0,1]+[j for j in S if j!=t])
        assert at(E,t)%p
        card.append((J(E,a)*at(H,b)-J(E,b)*at(H,a))%p)
    cuts=[J(hull(T),a,1)%p for a in S
          for T in combinations([t for t in S if t!=a],4)]
    assert (len(card),len(cuts))==(120,30)
    assert all(card) and all(cuts)
    assert (prod(card)%p,prod(cuts)%p)==want
    print('prime',p,'120 cardinal / 30 quartic products',*want)
assert 19-2-8==9 and 9-4==5 and 12-5==7 and 9-2==7
assert (3+7,4+6,4+7,2+7)==(10,10,11,9)
print('physical slot and signed grade budgets OK')
