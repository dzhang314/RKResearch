#!/usr/bin/env python3
"""Exact bidegree-(2,2) five-proper rank in the terminal-zero seventh band."""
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

def data_direct(T,p):
    q=(0,)+tmprod(((-t,1) for t in T),p)
    m=tuple(integer_primitive(q,t,p) for t in T)
    M=tuple(tuple(pow(t,i,p) for t in T) for i in range(1,6))
    V=invert(M,p)
    J=tuple(tuple(sum(u*pow(t,j+2,p)*pow(j+2,-1,p)
                      for j,u in enumerate(weights))%p for weights in V) for t in T)
    return m,J

def data_flint(T,p,R):
    x=R.gen()
    def ip(q):
        return R([0]+[int(q[i])*pow(i+1,-1,p) for i in range(q.degree()+1)])
    def hull(T):
        return prod((x-t for t in T),start=R.one())
    Q=x*hull(T)
    m=tuple(int(ip(Q)(t)) for t in T)
    A=[]
    for t in T:
        rest=tuple(s for s in T if s!=t)
        q=ip(x*hull(rest)*pow(t*prod(t-s for s in rest)%p,-1,p))
        A.append(tuple(int(q(u)) for u in T))
    return m,tuple(zip(*A))

def mixed(T,m,J,p):
    assert len(T)==5 and all(m)
    n=tuple(t*u%p for t,u in zip(T,m))
    d=(m[0]*n[1]-m[1]*n[0])%p
    assert d
    if direct:
        W=invert((m[:2],n[:2]),p)
        L=tuple(tuple((-a*m[i]-b*n[i])%p for i in (2,3,4)) for a,b in W)
    else:
        d1=pow(d,-1,p)
        L=(tuple(-d1*(m[i]*n[1]-n[i]*m[1])%p for i in (2,3,4)),
           tuple(-d1*(m[0]*n[i]-n[0]*m[i])%p for i in (2,3,4)))
    L+=tuple(tuple(int(i==j) for j in range(3)) for i in range(3))
    assert all(sum(f*t[h] for f,t in zip(v,L))%p==0 for v in (m,n) for h in range(3))
    D=tuple(prod(t-s for s in T if s!=t)%p for t in T)
    equations=[]
    # Reciprocal relation: Delta_j * lambda_j * V_j is constant.
    for j in range(1,5):
        equations.append(tuple(tuple(((D[j]*L[j][i]) if k==j else
                                     (-D[0]*L[0][i]) if k==0 else 0)%p
                              for k in range(5)) for i in range(3)))
    for a in (0,1):
        q=tuple(tuple(sum(L[u][i]*t**a*J[u][j] for u,t in enumerate(T))%p
                      for j in range(5)) for i in range(3))
        for b in (0,1):
            equations.append(tuple(tuple(w*t**b%p for t,w in zip(T,q0)) for q0 in q))
    assert len(equations)==8
    return d,equations

def matrix(eq,p):
    left={v:i for i,v in enumerate(combinations_with_replacement(range(3),2))}
    right={v:i for i,v in enumerate(combinations_with_replacement(range(5),2))}
    assert len(left)==6 and len(right)==15
    for F in eq:
        for a in range(3):
            for b in range(5):
                u=[0]*90
                for i in range(3):
                    I=left[tuple(sorted((i,a)))]*15
                    for j in range(5):
                        J=right[tuple(sorted((j,b)))]
                        u[I+J]=F[i][j]%p
                yield u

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

for p in (202751,202987):
    ns=roots(p)
    if not direct:
        from flint import fmpz_mod_poly_ctx,nmod_mat
        R=fmpz_mod_poly_ctx(p)
    lead=mu=1
    ranks=[]
    for T in combinations(ns,5):
        m,J=data_direct(T,p) if direct else data_flint(T,p,R)
        d,eq=mixed(T,m,J,p)
        rows=list(matrix(eq,p))
        assert len(rows)==120 and all(len(row)==90 for row in rows)
        q=rank_direct(rows,p) if direct else nmod_mat(rows,p).rank()
        assert q==90
        lead=lead*d%p
        mu=mu*prod(m)%p
        ranks.append(q)
    assert len(ranks)==6 and lead and mu
    print(p,'six proper five-subsets; primitive and pivot products',mu,lead,
          '; bidegree-(2,2) ranks',ranks)
