#!/usr/bin/env python3
"""Exact primary shared head rank at a literal prefix with only one signed copy."""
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

def linear_and_mixed(a,T,J,p):
    assert len(T)==5 and all(i%p for i in J[a])
    m=tuple(tuple(w*pow(t,k,p)%p for t,w in zip(T,J[a])) for k in range(3))
    if direct:
        W=invert(tuple(r[:3] for r in m),p)
        pivot=prod(J[a][i] for i in range(3))*prod(T[j]-T[i] for j in range(3) for i in range(j))%p
    else:
        from flint import nmod_mat
        A=nmod_mat([list(r[:3]) for r in m],p)
        pivot=int(A.det())
        W=tuple(tuple(int(x) for x in r) for r in A.inv().tolist())
    assert pivot
    L=tuple(tuple(-sum(w*u[i] for w,u in zip(r,m))%p for i in (3,4)) for r in W)+((1,0),(0,1))
    assert all(sum(x*y[i] for x,y in zip(row,L))%p==0 for row in m for i in (0,1))
    D=tuple((t-a)*prod(t-u for u in T if t!=u)%p for t in T)
    eq=[]
    for j in range(1,5):
        eq.append(tuple(tuple(((D[j]*L[j][i]) if k==j else
                              (-D[0]*L[0][i]) if k==0 else 0)%p
                              for k in range(5)) for i in range(2)))
    for j in (0,1,2):
        eq.append(tuple(tuple(sum(u*pow(s,j,p)*r[i] for s,u,r in zip(T,J[t],L))%p
                              for t in T) for i in range(2)))
    assert len(eq)==7
    return pivot,eq

for p in (202751,202987):
    ns=roots(p)
    if not direct:
        from flint import nmod_mat
    dg=1
    for a in ns:
        T=tuple(t for t in ns if t!=a)
        J=readings((a,),T,p)
        pivot,eq=linear_and_mixed(a,T,J,p)
        M=list(matrix(eq,2,5,p))
        assert len(M)==70 and all(len(r)==45 for r in M)
        rc=rank_direct(M,p) if direct else nmod_mat(M,p).rank()
        assert rc==45
        dg=dg*pivot%p
    assert dg
    print(p,'six proper shared-first choices; three-linear pivot product',dg,
          '; complete rank 45/45 in both variable groups')
