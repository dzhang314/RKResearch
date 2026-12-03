#!/usr/bin/env python3
"""At the three published sole geometric survivors, test the forward primitive at z."""
from math import comb

survivors = (
    (151969, 113086, 41704),
    (90388477266463, 45927854603800, 69735941788346),
    (622290605501492615306086577, 580840284588290448268808154,
     43055157097019452634168776),
)

for p,u,expected in survivors:
    v=u
    z=(1-v)%p
    assert 0 not in (u,v,z) and 1 not in (u,v,z) and u!=z
    inv=lambda k:pow(k,-1,p)
    rows=[[pow(u,i,p)*inv(i+j+2)%p for i in range(5)] for j in (0,1)]
    rows += [[sum(pow(-v,k,p)*comb(i,k)*inv(k+j+2)
                  for k in range(i+1))%p for i in range(5)] for j in (0,1)]
    original=[r[:] for r in rows]
    for i in range(4):
        k=next(k for k in range(i,4) if rows[k][i])
        rows[i],rows[k]=rows[k],rows[i]
        rows[i]=[a*inv(rows[i][i])%p for a in rows[i]]
        for k in range(4):
            if k!=i:
                c=rows[k][i]
                rows[k]=[(a-c*b)%p for a,b in zip(rows[k],rows[i])]
    q=[-r[4]%p for r in rows]+[1]
    assert all(sum(a*b for a,b in zip(r,q))%p==0 for r in original)
    value=sum(q[i]*(pow(z,i+3,p)*inv(i+3)-u*pow(z,i+2,p)*inv(i+2))
              for i in range(5))%p
    assert value==expected and value!=0
    print(p,u,z,value)
