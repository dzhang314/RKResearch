#!/usr/bin/env python3
"""Fixed omitted-pivot products, independent of moving-norm arithmetic."""
from itertools import combinations
from math import isqrt,prod
from fractions import Fraction

def hull(xs):
    c=[1]
    for x in xs:
        f=[0]*(len(c)+1)
        for j,a in enumerate(c):
            f[j]-=x*a
            f[j+1]+=a
        c=f
    return c
def num(p,a,k):
    by_int=sum(v*(420//(j+k+1))*a**(j+k+1) for j,v in enumerate(p))
    by_rat=sum(Fraction(v*a**(j+k+1),j+k+1) for j,v in enumerate(p))
    assert Fraction(by_int,420)==by_rat
    return by_int
def split(p,rs,poly):
    assert all(p%j for j in range(2,isqrt(p)+1))
    assert len(set(rs))==len(rs) and poly[-1]*420%p
    assert [v*poly[-1]%p for v in hull(rs)]==[v%p for v in poly]

p=40849
nodes=[0,30310,20819,9891,8685,8419,435]
split(p,nodes,[0,7,-168,1260,-4200,6930,-5544,1716])
reflected=[(1-a)%p for a in nodes]
assert all(reflected)
fixed=[num(hull(T),a,0)%p for a in reflected
       for T in combinations([x for x in reflected if x!=a],3)]
assert len(fixed)==140 and all(fixed) and prod(fixed)%p==16074
print('fixed reflected Radau',p,140,'complementary cubics; product',16074)

D=[1,-27,225,-825,1485,-1287,429]
for p,T,want in [(131,[4,12,27,105,120,128],(92,69)),
          (1237,[184,435,507,731,803,1054],(827,155))]:
    split(p,T,D)
    assert not ({0,1}&set(T))
    R=[1]+T # the active reflected origin 0 is excluded from any P
    vals=[[num(hull(xs),a,k)%p for a in T
           for xs in combinations([x for x in R if x!=a],4)] for k in (1,2)]
    assert list(map(len,vals))==[90,90] and all(all(v) for v in vals)
    assert tuple(prod(v)%p for v in vals)==want
    print('fixed endpoint-zero Lobatto',p,90,'complementary quartics; products',*want)

assert 13+4+2==14+4+1==19
assert 7-4==3 and 8-4==4 and 5-4==1
print('head fit and original physical role budgets OK')
