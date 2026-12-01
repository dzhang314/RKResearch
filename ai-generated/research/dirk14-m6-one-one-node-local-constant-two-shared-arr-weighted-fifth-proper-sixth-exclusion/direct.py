#!/usr/bin/env python3
"""Independent standard-library replay via direct divided differences and padded determinants."""
from itertools import permutations
from math import isqrt

D=(1,-27,225,-825,1485,-1287,429)
for p in (1237,202751,202987):
    assert p>13 and 429%p and all(p%i for i in range(2,isqrt(p)+1))
    def trim(a):
        a=[v%p for v in a]
        while a and not a[-1]: a.pop()
        return tuple(a)
    def sc(a,k):return trim(v*k for v in a)
    def add(a,b):return trim((a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0) for i in range(max(len(a),len(b))))
    def mul(a,b):
        if not a or not b:return ()
        c=[0]*(len(a)+len(b)-1)
        for i,x in enumerate(a):
            for j,y in enumerate(b): c[i+j]+=x*y
        return trim(c)
    def power(a,k):
        r=(1,)
        for i in range(k):r=mul(r,a)
        return r
    def value(a,t):
        r=0
        for v in reversed(a):r=(r*t+v)%p
        return r
    def compose(a,b):
        r=()
        for v in reversed(a):r=add(mul(r,b),(v,))
        return r
    def product(labels):
        r=(1,)
        for t in labels:r=mul(r,(-t,1))
        return r
    def integral(a,t):
        return value((0,)+tuple(v*pow(i+1,-1,p)%p for i,v in enumerate(a)),t)
    def gauss(A):
        n=len(A);out=1
        for i in range(n):
            j=next((j for j in range(i,n) if A[j][i]%p),None)
            if j is None:return 0
            if i!=j:A[i],A[j]=A[j],A[i];out=-out
            out=out*A[i][i]%p
            for k in range(i+1,n):
                c=A[k][i]*pow(A[i][i]%p,-1,p)%p
                for h in range(i+1,n):A[k][h]=(A[k][h]-c*A[i][h])%p
        return out
    def syl(f,g):
        assert len(f)==len(g)==7
        cols=[(0,)*j+h+(0,)*(5-j) for h in (f,g) for j in range(6)]
        return gauss([list(r) for r in zip(*cols)])
    def fit(xs,ys):
        c=list(ys)
        for k in range(1,len(xs)):
            for j in range(len(xs)-1,k-1,-1):
                c[j]=(c[j]-c[j-1])*pow((xs[j]-xs[j-k])%p,-1,p)%p
        ans=()
        for x,y in reversed(tuple(zip(xs,c))):ans=add(mul(ans,(-x,1)),(y,))
        assert tuple(value(ans,x) for x in xs)==tuple(ys)
        return ans
    grid=tuple(x for x in range(p) if value(D,x)==0)
    assert len(grid)==6 and 0 not in grid and 1 not in grid and {(1-x)%p for x in grid}==set(grid)
    assert sc(product(grid),429)==trim(D)
    C={};cards={}
    for t in grid:
        q=sc(product(x for x in grid if x!=t),429)
        d=value(q,t)
        assert d and mul(q,(-t,1))==trim(D)
        u=integral(mul((0,-1,1),q),1)
        assert u
        C[t]=t*(t-1)*pow(u,-1,p)%p
        cards[t]=sc(mul((0,1),q),pow(t*d%p,-1,p))
        assert value(cards[t],t)==1 and value(cards[t],0)==0
    X=(0,1)
    H=(1,-4,1);G=(0,-1,-1)
    collision=(2,-3,1)
    K=mul(mul((1,2,1),(-1,2)),(5,-14,5))
    W=(-2,-8,36,-11,1)
    assert add(mul(X,H),sc(G,-1))==mul(X,collision)
    assert add(power(H,4),K)==mul(mul(collision,(1,-2,1)),W)
    n=0
    for b,s in permutations(grid,2):
        ds=tuple(d for d in grid if d not in (b,s))
        L=product(ds)
        for r in (b,s):
            opp=cards[(1-r)%p]
            assert compose(opp,(1,-1))==add(cards[r],sc(D,-value(cards[r],1)))
            vals=tuple(C[d]*pow(integral(opp,1-d),-1,p)%p for d in ds)
            Q0=fit(ds,vals)
            Q1=fit(ds,tuple(d*v%p for d,v in zip(ds,vals)))
            assert len(Q0)==4 and add(mul(X,Q0),sc(L,-Q0[3]))==Q1
            q0,q1=compose(Q0,(0,b)),compose(Q1,(0,b))
            assert len(q0)==4
            p0=q0
            p1=tuple(q1)+(0,)*(4-len(q1))
            # Direct divided difference of q0 at (r,G/H).
            d0=()
            for i in range(1,4):
                for k in range(i):
                    t=mul(mul(power(X,i-1-k),power(G,k)),power(H,2-k))
                    d0=add(d0,sc(t,p0[i]))
            f=add(sc(mul(mul(X,H),d0),-1),mul(mul((1,-2,1),W),q0))
            # Homogenized bivariate alternant divided by (r−G/H).
            g=()
            for i in range(1,4):
                for j in range(i):
                    e=p1[i]*p0[j]-p0[i]*p1[j]
                    for k in range(i-j):
                        term=mul(mul(power(X,i-1-k),power(G,j+k)),power(H,2-j-k))
                        g=add(g,sc(term,e))
            def hom(q):
                r=()
                for i,a in enumerate(q):r=add(r,sc(mul(power(G,i),power(H,3-i)),a))
                return r
            assert mul(collision,f)==add(mul(H,hom(q0)),mul(K,q0))
            assert mul(mul(X,collision),g)==add(mul(q1,hom(q0)),sc(mul(q0,hom(q1)),-1))
            assert syl(f,g),(p,b,s,r)
            n+=1
    assert n==60
    print(p,"60 actual ARR proper-sixth targets; full (6,6), no common r")
