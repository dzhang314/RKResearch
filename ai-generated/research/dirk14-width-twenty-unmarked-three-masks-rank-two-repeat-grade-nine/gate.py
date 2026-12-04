#!/usr/bin/env python3
from fractions import Fraction as Q
from math import comb
import sys

mode=sys.argv[1]
L=[(-1)**(7-j)*comb(7,j)*comb(7+j,j) for j in range(8)]
assert [sum(L[k]*comb(k,j)*(-1)**j for k in range(j,8)) for j in range(8)]==[-x for x in L]
for y0,y1,t0,t1 in ((Q(2,3),Q(-3,5),Q(4,7),Q(-2,5)),(Q(4),Q(9),Q(1,2),Q(7,3))):
    S=[t0*y0**j+t1*y1**j for j in range(1,4)]
    b=2*S[0]/y1**2
    D3=S[1]-b*y1**3/3
    D4=S[2]-b*y1**4/4
    assert D4==(y0+y1)*D3+b*y1**3*(y1-2*y0)/12
print('actual reflected recurrence: local D3/D4 yields exact clock doubling')

def det(a,p):
    a=[row[:] for row in a]
    z=1
    for j in range(len(a)):
        h=next(i for i in range(j,len(a)) if a[i][j]%p)
        if h!=j:a[j],a[h]=a[h],a[j];z=-z
        v=a[j][j]%p
        z=z*v%p
        for i in range(j+1,len(a)):
            r=a[i][j]*pow(v,-1,p)%p
            a[i]=[(x-r*y)%p for x,y in zip(a[i],a[j])]
    return z%p
def rem(f,g,p):
    f=[x%p for x in f]
    while len(f)>=len(g):
        i=len(f)-len(g)
        q=f[-1]*pow(g[-1],-1,p)%p
        for j in range(len(g)):f[i+j]=(f[i+j]-q*g[j])%p
        while f and not f[-1]:f.pop()
    return f
G=[v*2**j for j,v in enumerate(L)]
for p,v in ((1237,485),(1493,269)):
    assert L[-1]%p and G[-1]%p
    if mode=='fast':
        a,b=[x%p for x in L],[x%p for x in G]
        while b:a,b=b,rem(a,b,p)
        assert len(a)==1 and a[0]
    else:
        rows=[]
        for f in (list(reversed(L)),list(reversed(G))):
            for j in range(7):rows.append([0]*j+f+[0]*(6-j))
        assert det(rows,p)==v
    print(f'{p}: Gaussian clock polynomial and its doubled translate are coprime')
