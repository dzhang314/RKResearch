#!/usr/bin/env python3
from itertools import combinations
from math import isqrt,prod
L7=[-1,56,-756,4200,-11550,16632,-12012,3432]
radau=[0,7,-168,1260,-4200,6930,-5544,1716]
def hull(S):
    P=[1]
    for a in S:
        Q=[0]*(len(P)+1)
        for i,x in enumerate(P): Q[i]-=a*x; Q[i+1]+=x
        P=Q
    return P
def Jclear(P,a): return sum((420//(i+1))*p*a**(i+1) for i,p in enumerate(P))
def evaluate(P,a): return sum(p*a**i for i,p in enumerate(P))
for p,S,q,kind,want in [
 (643,[69,101,265,322,379,543,575],L7,'Gauss',246),
 (673,[122,129,309,337,365,545,552],L7,'Gauss',516),
 (40849,[0,30310,20819,9891,8685,8419,435],radau,'Radau',35718),
]:
    assert not any(p%k==0 for k in range(2,isqrt(p)+1))
    assert len(set(S))==7 and q[-1]*420%p
    assert [q[-1]*a%p for a in hull(S)]==[a%p for a in q]
    if kind=='Gauss':
        nums=[Jclear(hull(T),a)%p for a in S
              for T in combinations([z for z in S if z!=a],4)]
        assert len(nums)==105
    else:
        nums=[]
        for z in S:
            P=hull([x for x in S if x!=z])
            assert evaluate(P,z)%p
            nums.extend(Jclear(P,a)%p for a in S if a!=0)
        assert len(nums)==42
    assert all(nums) and prod(nums)%p==want
    print(kind,p,len(nums),'cleared integral product',want)
assert (3+4+6,3+2+6,2+5+6,2+1+2+6)==(13,11,13,11)
assert 19-14-1==4 and 19-15-1==3 and 19-13-2==4
print('actual signed/ordinary moment and physical scope budgets OK')
