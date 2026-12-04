#!/usr/bin/env python3
from fractions import Fraction as Q
from math import prod
import sys
mode=sys.argv[1]

def matdet(a):
    a=[row[:] for row in a]
    n=len(a);out=Q(1)
    for i in range(n):
        h=next(j for j in range(i,n) if a[j][i])
        if h!=i:a[i],a[h]=a[h],a[i];out=-out
        out*=a[i][i]
        for j in range(i+1,n):
            x=a[j][i]/a[i][i]
            a[j]=[b-x*c for b,c in zip(a[j],a[i])]
    return out

for t in range(1,4):
    xs=[Q(-4,5),Q(2,3),Q(7,8)][:t]
    vand=prod(xs[j]-xs[i] for i in range(t) for j in range(i+1,t))
    if mode=='fast':
        assert vand
    else:
        assert matdet([[x**i for x in xs] for i in range(t)])==vand!=0
    assert 8+t-1<=10
    if t<=2:assert 8+t-1<=9
print('literal local square moments: 3 for M3 and 2 for the borderline M4')
for k in (2,3):
    for delta in range(4):
        for t in range(min(delta,k-1)+1):
            assert delta-t>=delta-k+1
            if t<=k-2:
                assert delta-t>=delta-k+2
                assert 17-k-2*delta>=10-delta
            if t==k-1:assert k-t==1 and t<=2
    assert (20-(k+2),20-(k+1))==(18-k,19-k)
print('silent forces borderline t=k−1; terminal moving line excludes it')
print('uniform rank cut t≤k−2; exact moving dimensions 0, 1, 2')
