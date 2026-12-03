#!/usr/bin/env python3
"""Exact six-proper rank from the first-five zero-exterior base and two advances."""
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
# Each exact NumPy dot has at most 700 terms <= (202987-1)^2.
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

A={m:i for i,m in enumerate(mon(4,3))}
B={m:i for i,m in enumerate(mon(5,3))}
W=len(A)*len(B)
assert W==700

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
    M=[row for f in all_eq for row in rows(p,f,2,2,0)]
    assert len(M)==1050
    K,r=nullspace(M,p)
    assert r==35
    return m,K,r,L

def sixth(p,T,r,L):
    if direct:
        card=invert(tuple(tuple(pow(t,i,p) for t in T) for i in range(1,6)),p)
        coeff=tuple(times((-r,1),(0,)+u,p) for u in card)
        J=tuple(tuple(integer_primitive(u,t,p) for u in coeff) for t in (*T,r))
    else:
        R=fmpz_mod_poly_ctx(p)
        x=R.gen()
        coeff=[]
        for t in T:
            others=tuple(s for s in T if s!=t)
            h=t*prod(t-s for s in others)%p
            coeff.append((x-r)*x*prod((x-s for s in others),start=R.one())*pow(h,-1,p))
        def ip(q,t):
            return int(R([0]+[int(q[k])*pow(k+1,-1,p) for k in range(q.degree()+1)])(t))
        J=tuple(tuple(ip(u,t) for u in coeff) for t in (*T,r))
    A1=tuple(tuple(sum(w[i]*pow((t-r)%p,-1,p)*q[j]
                      for w,t,q in zip(L,T,J))%p for j in range(5)) for i in range(4))
    B1=J[-1]
    P={}
    # A0 B1 - A1 B0, combining the two powers of V.
    for i,row in enumerate(A1):
        for j,t in enumerate(T):
            for k,s in enumerate(T):
                u=(i,*sorted((j,k)))
                P[u]=(P.get(u,0)+row[j]*B1[k]*(s-t))%p
    out=[]
    for l in mon(4,2):
        for v in mon(5,1):
            q=[0]*W
            for (i,j,k),c in P.items():
                a0=plus(l,unit(4,i))
                b0=plus(plus(v,unit(5,j)),unit(5,k))
                ix=A[a0]*len(B)+B[b0]
                q[ix]=(q[ix]+c)%p
            out.append(q)
    return out

for p in (202751,202987):
    ns=roots(p)
    pure=1
    ranks=[]
    for r in ns:
        T=tuple(t for t in ns if t!=r)
        m,K,n,L=base(p,T)
        pure=pure*prod(m)%p
        C=sixth(p,T,r,L)
        assert len(C)==50 and all(len(row)==W for row in C)
        if direct:
            M=(np.asarray(C,dtype=np.int64)@K)%p
            d=len(echelon(M,p)[1])
        else:
            d=(nmod_mat(C,p)*K).rank()
        assert n==35 and d==15
        ranks.append(W-n+d)
    assert len(ranks)==6 and ranks==[680]*6 and pure
    print(p,'six fixed last proper choices; primitive product',pure)
    print(p,'base rank 665; compressed added rank 15; exact ranks',ranks,'of 700, boundary dimension 20')
