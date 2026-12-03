#!/usr/bin/env python3
"""Exact four-proper primitive rank in the original terminal-zero grade-seven band."""
from itertools import permutations
from math import isqrt,prod
from sys import argv
assert argv[1:] in ([],['direct'])
direct=bool(argv[1:])
H=(1,-27,225,-825,1485,-1287,429)

def at(v,w,p):
    a=0
    for q in reversed(v):
        a=(a*w+q)%p
    return a

def times(a,b,p):
    z=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            z[i+j]=(z[i+j]+x*y)%p
    return tuple(z)

def tmprod(a,p):
    z=(1,)
    for q in a:
        z=times(z,q,p)
    return z

def integer_primitive(P,t,p):
    return sum(w*pow(i+1,-1,p)*pow(t,i+1,p)
               for i,w in enumerate(P))%p

def invert(A,p):
    d=len(A)
    rows=[list(u)+[int(i==j) for j in range(d)] for i,u in enumerate(A)]
    for j in range(d):
        k=next(i for i in range(j,d) if rows[i][j]%p)
        rows[j],rows[k]=rows[k],rows[j]
        u=pow(rows[j][j]%p,-1,p)
        rows[j]=[t*u%p for t in rows[j]]
        for i in range(d):
            if i!=j:
                w=rows[i][j]
                rows[i]=[(a-w*b)%p for a,b in zip(rows[i],rows[j])]
    assert [r[:d] for r in rows]==[[int(i==j) for j in range(d)] for i in range(d)]
    return tuple(tuple(r[d:]) for r in rows)

def sparse_det(A,p):
    n=len(A)
    table=[1]+[0]*((1<<n)-1)
    for m in range(1,1<<n):
        col=[i for i in range(n) if m>>i&1]
        r=len(col)-1
        table[m]=sum((-1)**(r-j)*A[r][i]*table[m^(1<<i)]
                     for j,i in enumerate(col))%p
    return table[-1]

def roots(p):
    assert all(p%t for t in range(2,isqrt(p)+1))
    if direct:
        s=tuple(i for i in range(p) if at(H,i,p)==0)
        assert tuple(429*w%p for w in tmprod(((-t,1) for t in s),p))==tuple(w%p for w in H)
    else:
        from flint import fmpz_mod_poly_ctx
        R=fmpz_mod_poly_ctx(p)
        lc,fs=R(list(H)).factor()
        assert int(lc)==429 and all(q.degree()==k==1 for q,k in fs)
        s=tuple(sorted(int(-q[0]/q[1]) for q,k in fs))
        assert R(list(H))==429*prod((q for q,k in fs),start=R.one())
    assert len(s)==len(set(s))==6 and not ({0,1}&set(s))
    return s

def data_direct(T,p):
    q=(0,)+tmprod(((-t,1) for t in T),p)
    m=tuple(integer_primitive(q,t,p) for t in T)
    n=tuple(integer_primitive((0,)+q,t,p) for t in T)
    M=tuple(tuple(pow(t,i,p) for t in T) for i in range(1,5))
    V=invert(M,p)
    I=tuple(tuple(sum(u*pow(t,j+2,p)*pow(j+2,-1,p)
                      for j,u in enumerate(weights))%p for weights in V) for t in T)
    return m,n,I

def data_flint(T,p,R):
    x=R.gen()
    def ip(q):
        return R([0]+[int(q[i])*pow(i+1,-1,p) for i in range(q.degree()+1)])
    def hull(T):
        return prod((x-t for t in T),start=R.one())
    Q=x*hull(T)
    m,n=tuple(tuple(int(q(t)) for t in T) for q in (ip(Q),ip(x*Q)))
    A=[]
    for t in T:
        rest=tuple(s for s in T if s!=t)
        q=ip(x*hull(rest)*pow(t*prod(t-s for s in rest)%p,-1,p))
        A.append(tuple(int(q(u)) for u in T))
    return m,n,tuple(zip(*A))

def cert(T,m,n,I,p,R=None):
    d=(m[0]*n[1]-m[1]*n[0])%p
    assert d
    if direct:
        W=invert((m[:2],n[:2]),p)
        l=tuple(tuple((-r0*m[i]-r1*n[i])%p for i in (2,3)) for r0,r1 in W)+((1,0),(0,1))
    else:
        dv=pow(d,-1,p)
        l=(tuple(-dv*(m[i]*n[1]-n[i]*m[1])%p for i in (2,3)),
           tuple(-dv*(m[0]*n[i]-n[0]*m[i])%p for i in (2,3)),(1,0),(0,1))
    assert all(sum(s*u[j] for s,u in zip(w,l))%p==0 for w in (m,n) for j in (0,1))
    D=tuple(prod(t-s for s in T if s!=t)%p for t in T)
    mu=tuple(tuple(sum(l[i][a]*I[i][j] for i in range(4))%p for a in (0,1))
             for j in range(4))
    if direct:
        C=tuple(tuple(w*pow(D[j],-1,p)%p for w in
                      tmprod((mu[j],)+tuple(u for i,u in enumerate(l) if i!=j),p))
                for j in range(4))
        g,h=(tuple(sum(pow(t,k,p)*w[i] for t,w in zip(T,C))%p for i in range(5)) for k in (0,1))
        assert g[-1] and h[-1]
        rows=[(0,)*i+tuple(reversed(q))+(0,)*(3-i) for q in (g,h) for i in range(4)]
        v=sparse_det(rows,p)
        u,w=g[-1],h[-1]
    else:
        v0=tuple(R(list(q)) for q in l)
        U=[R(list(q))*pow(D[i],-1,p)*
           prod((w for j,w in enumerate(v0) if j!=i),start=R.one()) for i,q in enumerate(mu)]
        g,h=(sum(pow(t,k,p)*q for t,q in zip(T,U)) for k in (0,1))
        assert g.degree()==h.degree()==4
        v=int(g.resultant(h))
        u,w=int(g[4]),int(h[4])
    assert v and all(m)
    return prod(m)%p,d,u,w,v

for p in (202751,202987):
    ns=roots(p)
    if not direct:
        from flint import fmpz_mod_poly_ctx
        R=fmpz_mod_poly_ctx(p)
    total=[1]*5
    count=0
    for T in permutations(ns,4):
        if direct:q=cert(T,*data_direct(T,p),p)
        else:q=cert(T,*data_flint(T,p,R),p,R)
        total=[x*y%p for x,y in zip(total,q)]
        count+=1
    assert count==360 and all(total)
    print(p,count,'ordered proper quadruples; primitive, pivot, two leaders and resultant products:',*total)
