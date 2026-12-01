#!/usr/bin/env python3
"""Two-shared common seven earlier regulars: fixed four-point determinant."""
from itertools import combinations, permutations
from math import isqrt, prod

D=(1,-27,225,-825,1485,-1287,429)
for p in (1237,202751,202987):
    assert p>13 and 429%p and all(p%i for i in range(2,isqrt(p)+1))
    inv=lambda t:pow(t%p,-1,p)
    def val(c,t):
        a=0
        for q in reversed(c):a=(a*t+q)%p
        return a
    def mul(a,b):
        out=[0]*(len(a)+len(b)-1)
        for i,x in enumerate(a):
            for j,y in enumerate(b):out[i+j]=(out[i+j]+x*y)%p
        return out
    grid=tuple(t for t in range(p) if val(D,t)==0)
    assert len(grid)==6 and 0 not in grid and 1 not in grid and {(1-t)%p for t in grid}==set(grid)
    rec=[429]
    for t in grid:rec=mul(rec,(-t,1))
    assert rec==[v%p for v in D]
    I={}
    for r in grid:
        # Numerator of the normalized cardinal primitive; scale is r D'(r).
        q=[sum(D[k]*pow(r,k-j-1,p) for k in range(j+1,7))%p for j in range(6)]
        assert mul(q,(-r,1))==rec
        q2=[429]
        for t in grid:
            if t!=r:q2=mul(q2,(-t,1))
        assert q2==q and r*val(q,r)%p!=0
        for d in grid:
            if d!=r:I[r,d]=sum(q[i]*pow(d,i+2,p)*inv(i+2) for i in range(6))%p
    def gauss(A):
        a=[row[:] for row in A];ans=1
        for k in range(len(a)):
            i=next((i for i in range(k,len(a)) if a[i][k]%p),None)
            if i is None:return 0
            if i!=k:a[k],a[i]=a[i],a[k];ans=-ans
            v=a[k][k];ans=ans*v%p
            for i in range(k+1,len(a)):
                g=a[i][k]*inv(v)%p
                for j in range(k+1,len(a)):a[i][j]=(a[i][j]-g*a[k][j])%p
        return ans
    n=0
    for a,b in combinations(grid,2):
        A=[[I[a,d],d*I[a,d]%p,I[b,d],d*I[b,d]%p] for d in grid if d not in (a,b)]
        assert len(A)==4
        v=sum((-1)**sum(r[i]>r[j] for i,j in combinations(range(4),2))*
              prod(A[i][r[i]] for i in range(4)) for r in permutations(range(4)))%p
        assert v and v==gauss(A)
        n+=1
    assert n==15
    print(p,"15 literal pairs: common earlier seven excluded by direct signed and Gaussian 4x4 determinants")
