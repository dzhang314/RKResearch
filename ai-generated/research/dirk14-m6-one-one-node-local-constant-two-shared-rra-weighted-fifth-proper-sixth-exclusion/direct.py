#!/usr/bin/env python3
"""Independent RRA difference/alternant coefficients and 14-column determinants."""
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
        assert len(f)==7 and len(g)==9
        cols=[(0,)*j+f+(0,)*(7-j) for j in range(8)]
        cols += [(0,)*j+g+(0,)*(5-j) for j in range(6)]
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
    X=(0,1); H=trim((1,-4,1)); g0=trim((-1,-1)); G=mul(X,g0)
    first=trim((-1,1))
    second=mul(mul(first,H),(1,1))
    n=0
    for z,s in permutations(grid,2):
        ds=tuple(d for d in grid if d not in (z,s))
        W=product(ds)
        for u in (z,s):
            opp=cards[(1-u)%p]
            assert compose(opp,(1,-1))==add(cards[u],sc(D,-value(cards[u],1)))
            vals=tuple(C[d]*pow(integral(opp,1-d),-1,p)%p for d in ds)
            Q0=fit(ds,vals)
            Q1=fit(ds,tuple(d*v%p for d,v in zip(ds,vals)))
            assert len(Q0)==4 and add(mul(X,Q0),sc(W,-Q0[3]))==Q1
            q0=Q0; q1=Q1+(0,)*(4-len(Q1))
            A=sc(H,z)
            def hom(q,B):
                r=()
                for i,x in enumerate(q):r=add(r,sc(mul(power(A,i),power(B,3-i)),x))
                return r
            ap,bp=hom(q0,G),hom(q0,g0)
            d0=()
            for i in range(3):
                t=mul(mul(power(A,i),power(g0,3-i)),(1,)*(3-i))
                d0=add(d0,sc(t,-q0[i]))
            f=add(mul((-1,2),d0),sc(ap,3))
            g=()
            for i in range(1,4):
                for j in range(i):
                    c=(q1[i]*q0[j]-q0[i]*q1[j])*pow(z,i+j,p)
                    t=mul(mul(power(H,i+j-1),power(g0,5-i-j)),(0,)*(3-i)+(1,)*(i-j))
                    g=add(g,sc(t,c))
            assert mul(first,f)==add(mul((-1,2),bp),sc(mul((2,-1),ap),-1))
            assert mul(second,g)==add(mul(hom(q1,G),bp),sc(mul(ap,hom(q1,g0)),-1))
            assert syl(f,g),(p,z,s,u)
            n+=1
    assert n==60
    print(p,"60 actual RRA proper-sixth targets; full (6,8), no common r")
