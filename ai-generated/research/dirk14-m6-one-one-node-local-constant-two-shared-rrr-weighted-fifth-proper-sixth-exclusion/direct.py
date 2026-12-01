#!/usr/bin/env python3
"""Independent RRR pseudo-division and padded 10-column tests in stdlib."""
from itertools import permutations
from math import isqrt
from hashlib import sha256

D=(1,-27,225,-825,1485,-1287,429)
for p in (1237,202751,202987):
    assert p>13 and 429%p and all(p%i for i in range(2,isqrt(p)+1))
    def trim(a):
        a=[v%p for v in a]
        while a and not a[-1]: a.pop()
        return tuple(a)
    def sc(a,k):return trim(v*k for v in a)
    def add(a,b,sign=1):return trim((a[i] if i<len(a) else 0)+sign*(b[i] if i<len(b) else 0) for i in range(max(len(a),len(b))))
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
        assert len(f)==len(g)==6
        cols=[(0,)*j+h+(0,)*(4-j) for h in (f,g) for j in range(5)]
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
    dig=sha256();n=0
    for u,s in permutations(grid,2):
        ds=tuple(d for d in grid if d not in (u,s))
        W=product(ds)
        opp=cards[(1-u)%p]
        assert compose(opp,(1,-1))==add(cards[u],sc(D,-value(cards[u],1)))
        ys=tuple(C[d]*pow(integral(opp,1-d),-1,p)%p for d in ds)
        Q0=fit(ds,ys)
        Q1=fit(ds,tuple(d*v%p for d,v in zip(ds,ys)))
        assert len(Q0)==4 and add(mul(X,Q0),sc(W,-Q0[3]))==Q1
        Q1=Q1+(0,)*(4-len(Q1))
        B=[trim((q1,-q0)) for q0,q1 in zip(Q0,Q1)]
        l=B[3];w=sc(B[2],-1);v=B[1];t=sc(B[0],-1)
        a=add(mul(w,v),sc(mul(t,l),-6))
        b=mul(l,v)
        F=add(mul(power(v,3),add(a,mul(t,l),-1)),sc(mul(t,power(a,2)),-6))
        raw=()
        for i,c in enumerate(B):
            raw=add(raw,mul(mul(power(a,i),power(b,3-i)),c))
        assert raw==mul(l,mul(l,F))
        # Independent monic-clock pseudo-division: two exact cancellations
        # of the leading terms, never invert the unknown l.
        Phi=[(),(),sc(mul(t,power(v,2)),6),sc(mul(t,a),-24),sc(mul(v,a),3)]
        R=Phi[:]
        for k in (1,0):
            lead=R[k+3]
            R=[mul(c,l) for c in R]
            for i,c in enumerate(B):R[i+k]=add(R[i+k],mul(lead,c),-1)
            assert not R[k+3]
        R=R[:3]
        V0=[trim((Q1[3]*Q0[i]-Q0[3]*Q1[i],)) for i in range(3)]
        assert all(add(sc(l,Q0[i]),sc(B[i],-Q0[3]))==V0[i] for i in range(3))
        M=[add(mul(R[i],V0[j]),mul(R[j],V0[i]),-1) for i,j in ((0,1),(0,2),(1,2))]
        assert all(syl(F,m) for m in M),(p,u,s)
        dig.update((repr((u,s,F,tuple(M)))+"\n").encode())
        n+=1
    assert n==30
    print(p,"30 actual RRR target pairs: full (5,5), all three minors independently coprime",dig.hexdigest())
