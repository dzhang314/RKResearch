#!/usr/bin/env python3
"""Exact finite degree counters and independent formal block moment check."""
from fractions import Fraction as F
from sys import argv
assert len(argv)==2 and argv[1] in ("fast","direct")
direct=argv[1]=="direct"
count=0
for j in range(1,4):
    n=6-j
    for e in range(min(1,j-1)+1):
        for h in range(j-e):
            m=14-e-h
            for a in range(j-e-h):
                for p in range(4-j):
                    U=j-1-e-h
                    assert max(p+m-9,n+m-12)<=m-6-j < m-j+1+e
                    assert m-9-n==U and U+2*p+a<=m+n+a-15 < m-j+e
                    count+=1
profiles=[]
for j in range(1,4):
    n=6-j
    for e in range(min(1,j-1)+1):
        m=15-j
        h=j-e-1
        assert not(j==1) or (m==14 and 3+2*n==13 and h==0)
        assert not(j==2) or (m==13 and 3+2*n==11 and h<=1)
        assert not(j==3) or (m==12 and 3+2*n==9 and 1<=h<=2)
        for p in range(1,4-j):
            k=m-1
            A=2+2*n
            if j==1:
                assert k==13 and A==12 and h==0 and max(A,k+p-1)-p<=12
            if j==2:
                assert k==12 and A-p==9 and p==1
            profiles.append((j,e,p))
print("exact degree ledgers", count, len(profiles))
w=(F(2,7),F(-4,3),F(9,5))
d=(w[1]-w[2],w[2]-w[0],w[0]-w[1])
assert sum(d)==sum(di*x for di,x in zip(d,w))==0 and all(d)
for b in ((F(1,3),F(-1,7),F(3,5)),(F(3,19),F(5,17),F(-11,23))):
    mat=[[sum(bi*x**(i+j) for bi,x in zip(b,w)) for j in range(2)] for i in range(2)]
    B0,B1,B2=mat[0][0],mat[0][1],mat[1][1]
    assert B2 and B0*B2!=B1*B1
    u=(F(1),-B1/B2)
    z=[u[0]+u[1]*x for x in w]
    if direct:
        mass=sum(bi*zi for bi,zi in zip(b,z))
        norm=sum(bi*zi*zi for bi,zi in zip(b,z))
        assert sum(bi*zi*x for bi,zi,x in zip(b,z,w))==0
    else:
        mass=sum(a*x for a,x in zip(mat[0],u))
        norm=sum(mat[i][j]*u[i]*u[j] for i in range(2) for j in range(2))
        assert sum(a*x for a,x in zip(mat[1],u))==0
    assert mass==norm==B0-B1**2/B2!=0
    mu,k=F(5,7),F(-9,5)
    q=[(bi*x-mu*di)/k for bi,x,di in zip(b,w,d)]
    assert sum(q)==B1/k and sum(qi*x for qi,x in zip(q,w))==B2/k
print("formal signed support, norm and actual scalar/first q pools checked independently")
