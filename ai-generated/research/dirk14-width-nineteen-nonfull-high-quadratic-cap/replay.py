#!/usr/bin/env python3
from fractions import Fraction as Q
rows=[]
for physical_d in range(16,20):
    for distinct_d in range(16,physical_d+1):
        for ghosts in (2,3):
            for clean in range(4):
                if physical_d+ghosts+clean<=19:
                    rows.append((physical_d,distinct_d,ghosts,clean))
assert rows and all(k<=1 and n<=17 and n-r<=1 for n,r,g,k in rows)
assert sorted({r for _,r,_,_ in rows})==[16,17]
assert 2*(2+4)==12 and 2*2+2+4==10
assert 2*(1+5)==12 and 2*1+1+2+5==10
for a in (-3,-2,1,2,4):
    for b in (-4,-1,1,2,3):
        for u in (-2,-1,1,3):
            v=Q(-a*u,b)
            assert u*(a*u+b*v)-(a*u*u+b*v*v)==b*v*(u-v)
            if a*u*u+b*v*v==0:
                assert u==v and a+b==0
print('literal high-support budgets',rows)
print('paired square/signed grade budgets 12/10; two-amplitude eliminant OK')
