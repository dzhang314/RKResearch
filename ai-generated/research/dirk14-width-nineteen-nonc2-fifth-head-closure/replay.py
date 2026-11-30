#!/usr/bin/env python3
"""Exact Gauss L7 quartic omitted-pivot product in independent representations."""
from itertools import combinations
from math import isqrt,prod

L7=[-1,56,-756,4200,-11550,16632,-12012,3432]
cases={
 643: ([69,101,265,322,379,543,575],(190,189),(84,246)),
 673: ([122,129,309,337,365,545,552],(162,312),(509,407)),
 1321:([86,267,486,661,836,1055,1236],(1022,882),(160,500)),
}
def multiply(f,g):
    c=[0]*(len(f)+len(g)-1)
    for i,x in enumerate(f):
        for j,y in enumerate(g):c[i+j]+=x*y
    return c
def hull(xs):
    f=[1]
    for r in xs:f=multiply(f,[-r,1])
    return f
def horner(f,u,p):
    a=0
    for x in f[::-1]:a=(a*u+x)%p
    return a
for p,(rs,expected,clear_expected) in cases.items():
    assert all(p%x for x in range(2,isqrt(p)+1)) and p>60
    assert len(set(rs))==7 and all(0<x<p for x in rs)
    assert [3432*x%p for x in hull(rs)]==[x%p for x in L7]
    got=[[],[]];cleared=[[],[]]
    for omit in rs:
        for S in combinations([u for u in rs if u!=omit],4):
            P=hull(S)
            for k in (0,1):
                mod=[0]*(k+1)+[a*pow(i+k+1,-1,p)%p for i,a in enumerate(P)]
                j=horner(mod,omit,p)
                clear=sum(a*(60//(i+k+1))*omit**(i+k+1)
                          for i,a in enumerate(P))%p
                assert clear==60*j%p and j!=0
                got[k].append(j);cleared[k].append(clear)
    assert list(map(len,got))==[105,105]
    assert tuple(prod(g)%p for g in got)==expected
    assert tuple(prod(g)%p for g in cleared)==clear_expected
    print(p,rs,"105 paired cases; primitive / cleared products",expected,clear_expected)

