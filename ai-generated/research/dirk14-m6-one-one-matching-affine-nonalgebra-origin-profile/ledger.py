#!/usr/bin/env python3
"""Exact endpoint formal mass and original support degree budget."""
from fractions import Fraction as F
from sys import argv
assert len(argv)==2 and argv[1] in ("fast","direct")
direct=argv[1]=="direct"
count=0
for j in range(4):
    n=6-j
    for e in range(min(1,j)+1):
        for h in range(j-e+1):
            m=15-e-h
            for a in range(j-e-h+1):
                for p in range(4-j):
                    U=j-e-h
                    assert max(p+m-9,n+m-12)<=m-6-j<m-j+e
                    assert m-9-n==U and U+2*p+a<=m+n+a-15<m-j+e-1
                    count+=1
for j in range(1,4):
    m=15-j
    n=6-j
    assert (m,3+2*n,j-1)=={1:(14,13,0),2:(13,11,1),3:(12,9,2)}[j]
print("literal origin numerator cases",count)
for wa,wb in ((F(-3,5),F(9,8)),(F(7,2),F(6,7))):
    w=(F(0),wa,wb)
    d=(wa-wb,wb,-wa)
    kap,eta=F(7,2),F(-3,5)
    beta=F(1,56)
    for B1,B2 in ((F(0),F(2,3)),(F(-5,7),F(8,3))):
        B0=beta+B1**2/B2
        # Solve the genuine three distinct physical raw ordinary moments.
        br=(B2-wb*B1)/(wa*(wa-wb))
        bs=(B2-wa*B1)/(wb*(wb-wa))
        b=(B0-br-bs,br,bs)
        q=[(t*y-eta*di)/kap for t,y,di in zip(w,b,d)]
        Z=[(1-B1/B2*t) for t in w]
        if direct:
            assert sum(b)==B0 and sum(x*y for x,y in zip(b,w))==B1
            assert sum(x*y*y for x,y in zip(b,w))==B2
            assert sum(x*y for x,y in zip(b,Z))==sum(x*y*y for x,y in zip(b,Z))==beta
            assert sum(q)==B1/kap and sum(x*y for x,y in zip(q,w))==B2/kap
        else:
            assert B0-B1**2/B2==beta and Z[0]==1
            assert sum(d)==sum(i*j for i,j in zip(d,w))==0
            v=(F(1),-B1/B2)
            A=((B0,B1),(B1,B2))
            assert sum(A[i][j]*v[i]*v[j] for i in range(2) for j in range(2))==beta
print("exact raw signed gram and origin formal q/qw guard fixtures",4)
