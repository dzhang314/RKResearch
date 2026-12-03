#!/usr/bin/env python3
"""Guarded triple rank and exact boundary-ledger replay for the zero-exterior tail."""
from itertools import combinations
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

# Direct backend does not import FLINT. Every arithmetic operation is integer.
# Each exact NumPy dot has at most 403 terms <= (202987-1)^2.
if direct:
    import numpy as np
else:
    from flint import nmod_mat,fmpz_mod_poly_ctx

def mon(n,e):
    if n==1:return ((e,),)
    return tuple((i,)+v for i in range(e+1) for v in mon(n-1,e-i))

def unit(n,i):
    return tuple(int(j==i) for j in range(n))

def plus(a,b):
    return tuple(x+y for x,y in zip(a,b))

A={m:i for i,m in enumerate(mon(4,2))}
B={m:i for i,m in enumerate(mon(5,2))}
W=len(A)*len(B)
assert W==150

def rows(p,pol,a,b,z):
    # Coefficient vectors of every monomial multiple of the indicated degrees.
    for u in mon(4,a):
        for w in mon(5,b):
            row=[0]*(W*(z+1))
            for i,j,k,q in pol:
                u0=u if i<0 else plus(u,unit(4,i))
                w0=w if j<0 else plus(w,unit(5,j))
                idx=k*W+A[u0]*len(B)+B[w0]
                row[idx]=(row[idx]+q)%p
            yield row

def echelon(rows,p):
    Q=np.asarray(rows,dtype=np.int64).copy()
    assert Q.ndim==2
    piv=[]
    r=0
    for c in range(Q.shape[1]):
        possible=np.flatnonzero(Q[r:,c])
        if not len(possible):continue
        j=r+int(possible[0])
        if j!=r:Q[[j,r],:]=Q[[r,j],:]
        Q[r,c:]=(Q[r,c:]*pow(int(Q[r,c]),-1,p))%p
        if r+1<Q.shape[0]:
            Q[r+1:,c:]=(Q[r+1:,c:] - Q[r+1:,c:c+1]*Q[r,c:])%p
        piv.append(c)
        r+=1
        if r==Q.shape[0]:break
    return Q[:r],piv

def nullspace(M,p):
    if not direct:
        F,r=nmod_mat(M,p).nullspace()
        C=nmod_mat([[int(F[i,j]) for j in range(r)] for i in range(W)],p)
        assert nmod_mat(M,p)*C==nmod_mat(len(M),r,p)
        return C,r
    R,ps=echelon(M,p)
    free=tuple(i for i in range(W) if i not in ps)
    B=np.zeros((W,len(free)),dtype=np.int64)
    for j,i in enumerate(free):B[i,j]=1
    for i,c in reversed(tuple(enumerate(ps))):
        B[c]=(-R[i,c+1:]@B[c+1:])%p
    assert not np.any((np.asarray(M,dtype=np.int64)@B)%p)
    return B,len(free)

def base(p,T):
    m,C=data_direct(T,p) if direct else data_flint(T,p,fmpz_mod_poly_ctx(p))
    assert len(m)==5 and all(m)
    L=(tuple(-v*pow(m[0],-1,p)%p for v in m[1:]),)+tuple(unit(4,i) for i in range(4))
    assert all(sum(v*w[i] for v,w in zip(m,L))%p==0 for i in range(4))
    D=tuple(prod(t-s for s in T if s!=t)%p for t in T)
    all_eq=[]
    for j in range(1,5):
        all_eq.append([(i,r,0,L[r][i]*D[r]*sign%p)
                       for i in range(4) for r,sign in ((j,1),(0,-1))])
    mu=tuple(tuple(sum(C[r][j]*L[r][i] for r in range(5))%p for j in range(5))
             for i in range(4))
    for k in (0,1,2):
        all_eq.append([(i,j,0,mu[i][j]*pow(t,k,p)%p)
                       for i in range(4) for j,t in enumerate(T)])
    M=[row for f in all_eq for row in rows(p,f,1,1,0)]
    assert len(M)==140
    K,r=nullspace(M,p)
    assert r==31
    return m,K,r,L

def through_repeat(p,T,S,L):
    out=set(T)-set(S)
    assert len(out)==2
    if direct:
        card=invert(tuple(tuple(pow(t,i,p) for t in S) for i in range(1,4)),p)
    else:
        R=fmpz_mod_poly_ctx(p)
        z=R.gen()
    F=[]
    G={}
    degs=1
    for i,t in enumerate(S):
        j=T.index(t)
        a,b=tuple(s for s in S if s!=t)
        h=t*(t-a)*(t-b)%p
        pi=(-10*a*b,5*(a+b),-3)
        disc=(pi[1]**2-4*pi[0]*pi[2])%p
        guard=disc*at(pi,a,p)*at(pi,b,p)%p
        assert guard and h
        degs=degs*guard%p
        if direct:
            E=tmprod(((-a,1),(-b,1)),p)
            U=(0,)+card[i]
            assert at(U,t,p)==1 and all(at(U,s,p)==0 for s in (a,b,0))
            f=tuple(v*pow(60*h,-1,p)%p for v in times(pi,E,p))
        else:
            E=(z-a)*(z-b)
            U=z*E*pow(h,-1,p)
            q=-sum(int(U[k])*pow((k+1)*(k+2),-1,p)*z**(k-1) for k in range(1,4))*E
            assert q.degree()==4
            f=tuple(int(q[k]) for k in range(5))
        F.extend((-1,j,k,v) for k,v in enumerate(f))
        for s in S:
            if direct:
                C=integer_primitive((0,)+U,s,p)
                D=integer_primitive(U,s,p)
                coeff=times((C,-D),E,p)
            else:
                def ip(U,s):
                    return int(R([0]+[int(U[k])*pow(k+1,-1,p) for k in range(U.degree()+1)])(s))
                q=(ip(z*U,s)-ip(U,s)*z)*E
                coeff=tuple(int(q[k]) for k in range(4))
            wt=prod(s-u for u in out)%p
            for i,w in enumerate(L[T.index(s)]):
                for k,v in enumerate(coeff):
                    G[i,j,k]=(G.get((i,j,k),0)+v*w*wt)%p
    return degs,F,[(*r,w) for r,w in sorted(G.items()) if w]

def compressed(p,K,n,pol,a,b,z):
    M=list(rows(p,pol,a,b,z))
    q=len(M)
    D=[r[k*W:(k+1)*W] for k in range(z+1) for r in M]
    if direct:
        E=(np.asarray(D,dtype=np.int64)@K)%p
        C=E.reshape(z+1,q,n).transpose(1,0,2).reshape(q,(z+1)*n)
        R,ps=echelon(C,p)
        return R.tolist()
    E=(nmod_mat(D,p)*K).tolist()
    C=[sum((E[k*q+i] for k in range(z+1)),[]) for i in range(q)]
    R,r=nmod_mat(C,p).rref()
    return R.tolist()[:r]

KZ=12
for p in (202751,202987):
    ns=roots(p)
    pure=guard=1
    triples=0
    for T in combinations(ns,5):
        m,K,n,L=base(p,T)
        pure=pure*prod(m)%p
        for S in combinations(T,3):
            g,F,G=through_repeat(p,T,S,L)
            guard=guard*g%p
            f=compressed(p,K,n,F,2,1,4)
            g=compressed(p,K,n,G,1,1,3)
            assert len(f)==22 and len(g)==13
            v=[]
            for ds,z in ((f,4),(g,3)):
                for l in range(KZ-z+1):
                    v.extend([0]*(n*l)+r+[0]*(n*(KZ-z-l)) for r in ds)
            assert len(v)==328 and all(len(r)==403 for r in v)
            r=(len(echelon(v,p)[1]) if direct else nmod_mat(v,p).rank())
            assert r==301,(p,T,S,r)
            assert (W-n)*(KZ+1)+r==1848
            triples+=1
    assert triples==60 and pure and guard
    print(p,triples,'five-subset/three-subset placements; primitive and quadratic guard products',pure,guard)
    print(p,'base rank 119; compressed added rank 301; exact 1848 lower rank of 1950, boundary dimension 102')
