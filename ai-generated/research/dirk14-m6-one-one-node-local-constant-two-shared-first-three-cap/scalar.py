#!/usr/bin/env python3
"""Check the nested finite norm for two true marks seen on both actual prefixes."""
from itertools import combinations, product, permutations
from math import isqrt

D=(1,-27,225,-825,1485,-1287,429)
for p in (1237,202751,202987):
    assert p>13 and 429%p and all(p%i for i in range(2,isqrt(p)+1))
    inv=lambda a:pow(a%p,-1,p)
    def val(seq,x):
        y=0
        for v in reversed(seq): y=(x*y+v)%p
        return y
    def mul(a,b):
        c=[0]*(len(a)+len(b)-1)
        for i,x in enumerate(a):
            for j,y in enumerate(b): c[i+j]=(c[i+j]+x*y)%p
        return c
    grid=tuple(x for x in range(p) if val(D,x)==0)
    assert len(grid)==6 and 0 not in grid and 1 not in grid
    assert {(1-s)%p for s in grid}==set(grid)
    d=[429]
    for s in grid: d=mul(d,(-s,1))
    assert d==[v%p for v in D]
    C={}
    for a in grid:
        q=[sum(D[k]*pow(a,k-j-1,p) for k in range(j+1,7))%p for j in range(6)]
        assert mul(q,(-a,1))==d
        f=mul(q,(0,-1,1))
        integ=sum(v*inv(j+1) for j,v in enumerate(f))%p
        assert integ
        C[a]=a*(a-1)*inv(integ)%p
        assert C[a]
    def local(a,b,i):
        # Return the parameter polynomial and (12 phi(a),12 phi(b)).
        # 0 is fixed AAR, 1 has a as earlier mark, 2 has b as earlier mark.
        if i==0:
            return (0,1),((a**3*(2*b-a)%p,0),(b**3*(2*a-b)%p,0))
        if i==2:
            q,(B,A)=local(b,a,1)
            return q,(A,B)
        assert (a+b)%p!=0
        i0=inv(a+b)
        q=(b*a*a*i0%p,(a*a-4*a*b)*i0%p,1)
        A=(-a**4%p,2*a**3%p)
        B=((3*b**4-4*a*b**3)%p,(-4*b**3+6*a*b*b)%p)
        return q,(A,B)
    def rem(f,q):
        # Explicit monic reduction, valid even at a repeated quadratic root.
        n=len(q)-1
        r=list(f)+[0]*max(0,n-len(f))
        for j in range(len(r)-1,n-1,-1):
            for i in range(n): r[j-n+i]=(r[j-n+i]-r[j]*q[i])%p
        return r[:n]
    def det(a):
        # Independently check the nested norm with the multiplication determinant.
        out=0
        for r in permutations(range(len(a))):
            s=-1 if sum(r[i]>r[j] for i,j in combinations(range(len(a)),2))%2 else 1
            for i,j in enumerate(r): s=s*a[i][j]%p
            out=(out+s)%p
        return out
    def power_reduced(q,n):
        return rem([0]*n+[1],q)
    def linear_norm(a,b,q):
        if len(q)==2: return a%p  # placeholder variable is forced zero
        f0,f1,_=q
        return (a*a-f1*a*b+f0*b*b)%p

    cnt=[0,0,0]
    for a,b in combinations(grid,2):
        for i,j in product(range(3),repeat=2):
            nx,ny=(i!=0),(j!=0)
            if not nx and not ny: continue  # separate double-AAR leaf
            f,(Fx,Gx)=local(a,b,i)
            g,(Fy,Gy)=local((1-a)%p,(1-b)%p,j)
            H=[[ (C[b]*Fx[r]*Fy[s]-C[a]*Gx[r]*Gy[s])%p for s in range(2)] for r in range(2)]
            A,B=[H[0][0],H[1][0]],[H[0][1],H[1][1]]
            if not ny:
                N=A
            else:
                AA,AB,BB=mul(A,A),mul(A,B),mul(B,B)
                N=[(a0-g[1]*b0+g[0]*c0)%p for a0,b0,c0 in zip(AA,AB,BB)]
            E=rem(N,f)
            norm=linear_norm(E[0],E[1] if nx else 0,f)
            assert norm!=0
            bas=list(product(range(len(f)-1),range(len(g)-1)))
            matrix=[[sum(H[s][t]*power_reduced(f,x+s)[u]*power_reduced(g,y+t)[v]
                         for s,t in product(range(2),repeat=2))%p
                     for x,y in bas] for u,v in bas]
            assert len(matrix)==(2 if nx!=ny else 4) and det(matrix)==norm
            cnt[nx+ny]+=1
    assert cnt==[0,60,60]
    print(p,"60 one-quadratic and 60 two-quadratic actual paired prefixes excluded; nested norms = independent 2x2/4x4 determinants")
