#!/usr/bin/env python3
"""Exact bidegree-(2,2) reads for shared-only signed raws before the repeat."""
from itertools import combinations,combinations_with_replacement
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

def rank_direct(rows,p):
    pivots={}
    for row in rows:
        for k,u in enumerate(row):
            if not u:continue
            if k not in pivots:
                d=pow(u,-1,p)
                pivots[k]=[w*d%p for w in row[k:]]
                break
            for i,q in enumerate(pivots[k],k):
                row[i]=(row[i]-u*q)%p
    return len(pivots)

def readings(S,T,p):
    n=len(T)
    if direct:
        card=invert(tuple(tuple(pow(t,i,p) for t in T) for i in range(1,n+1)),p)
        u=tmprod(((-t,1) for t in S),p)
        P=tuple(times(u,(0,)+q,p) for q in card)
        return {t:tuple(integer_primitive(q,t,p) for q in P) for t in S+T}
    from flint import fmpz_mod_poly_ctx
    R=fmpz_mod_poly_ctx(p)
    x=R.gen()
    hull=lambda ts:prod((x-t for t in ts),start=R.one())
    P=tuple(x*hull(S)*hull(tuple(s for s in T if s!=t))*
            pow(t*prod(t-s for s in T if s!=t)%p,-1,p) for t in T)
    I=tuple(R([0]+[int(q[i])*pow(i+1,-1,p) for i in range(q.degree()+1)]) for q in P)
    return {t:tuple(int(f(t)) for f in I) for t in S+T}

def coeffs(S,T,J,p):
    R=len(S)
    n=len(T)
    m=n-2
    N=3-R
    assert R*N==2
    s,t=(tuple(u*pow(t,j,p)%p for u,t in zip(J[a],T)) for a in S for j in range(N))
    delta=(s[0]*t[1]-s[1]*t[0])%p
    assert delta
    if direct:
        W=invert((s[:2],t[:2]),p)
        L=tuple(tuple((-a*s[i]-b*t[i])%p for i in range(2,n)) for a,b in W)
    else:
        d=pow(delta,-1,p)
        L=(tuple(-d*(s[i]*t[1]-t[i]*s[1])%p for i in range(2,n)),
           tuple(-d*(s[0]*t[i]-t[0]*s[i])%p for i in range(2,n)))
    L+=tuple(tuple(int(i==j) for j in range(m)) for i in range(m))
    assert all(sum(u*x[i] for u,x in zip(q,L))%p==0 for q in (s,t) for i in range(m))
    D=tuple(prod(x-a for a in S)*prod(x-y for y in T if y!=x)%p for x in T)
    eq=[]
    for j in range(1,n):
        eq.append(tuple(tuple(((D[j]*L[j][i]) if k==j else
                              (-D[0]*L[0][i]) if k==0 else 0)%p
                              for k in range(n)) for i in range(m)))
    for i in range(2):
        for j in range(N):
            eq.append(tuple(tuple(pow(t,i,p)*sum(u*pow(s,j,p)*l[k]
                            for u,s,l in zip(J[t],T,L))%p for t in T) for k in range(m)))
    assert len(eq)==n-1+2*N
    return delta,eq

def matrix(eq,m,n,p):
    L={v:i for i,v in enumerate(combinations_with_replacement(range(m),2))}
    R={v:i for i,v in enumerate(combinations_with_replacement(range(n),2))}
    for f in eq:
        for a in range(m):
            for b in range(n):
                w=[0]*(len(L)*len(R))
                for i in range(m):
                    ix=L[tuple(sorted((i,a)))]*len(R)
                    for j in range(n):
                        w[ix+R[tuple(sorted((j,b)))]]=f[i][j]%p
                yield w

for p in (202751,202987):
    ns=roots(p)
    if not direct:
        from flint import nmod_mat
    for k,ncaps in ((1,90),(2,30)):
        res=1
        count=0
        for S in combinations(ns,k):
            T=tuple(t for t in ns if t not in S)
            J=readings(S,T,p)
            d,eq=coeffs(S,T,J,p)
            A=list(matrix(eq,len(T)-2,len(T),p))
            assert all(len(row)==ncaps for row in A)
            rk=rank_direct(A,p) if direct else nmod_mat(A,p).rank()
            assert rk==ncaps
            res=res*d%p
            count+=1
        assert count==(6 if k==1 else 15) and res
        print(p,k,'actual shared-only raws;',count,'proper subsets; fixed linear-pivot product',res,
              '; complete bidegree rank',ncaps)
