#!/usr/bin/env python3
"""Full rank with exactly two exterior predecessors of the actual first shared head."""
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

def mon(n,e):
    if n==1:return ((e,),)
    return tuple((i,)+v for i in range(e+1) for v in mon(n-1,e-i))

def unit(n,i):
    return tuple(int(j==i) for j in range(n))

def plus(a,b):
    return tuple(x+y for x,y in zip(a,b))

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

if direct:
    import numpy as np
else:
    from flint import nmod_mat

def gate(T,a,J,p):
    P=T.index(a)
    m=tuple((t-a)*u%p for t,u in zip(T,J[a]))
    assert m[P]==0 and all(m[i] for i in range(6) if i!=P)
    assert all(J[t][P] for t in T if t!=a)
    p0=next(i for i in range(6) if i!=P)
    free=tuple(i for i in range(6) if i!=p0)
    w=pow(m[p0],-1,p)
    K=tuple(tuple((-m[j]*w%p if i==p0 else int(i==j)) for j in free)
             for i in range(6))
    assert all(sum(x*z[k] for x,z in zip(m,K))%p==0 for k in range(5))
    D=tuple(prod(t-s for s in T if s!=t)%p for t in T)
    E=[]
    for j in range(1,6):
        E.append(tuple(tuple(((K[j][k]*D[j]) if i==j else
                             (-K[0][k]*D[0]) if i==0 else 0)%p
                             for k in range(5)) for i in range(6)))
    for i in range(3):
        for j in (0,1):
            E.append(tuple(tuple(pow(t,i,p)*sum(u*pow(w,j,p)*l[k]
                              for u,w,l in zip(J[t],T,K))%p
                              for k in range(5)) for t in T))
    L={e:i for i,e in enumerate(mon(6,2))}
    R={e:i for i,e in enumerate(mon(5,3))}
    assert len(L)*len(R)==735
    A=[]
    for F in E:
        for u in mon(6,1):
            for v in mon(5,2):
                row=[0]*735
                for i,F0 in enumerate(F):
                    x=L[plus(u,unit(6,i))]*len(R)
                    for j,w in enumerate(F0):
                        row[x+R[plus(v,unit(5,j))]]=w
                A.append(row)
    assert len(A)==990
    r=len(echelon(A,p)[1]) if direct else nmod_mat(A,p).rank()
    return r,prod(m[i]*J[T[i]][P] for i in range(6) if i!=P)%p

for p in (202751,202987):
    T=roots(p)
    J=readings((),T,p)
    rank=[]
    prodg=1
    for a in T:
        r,g=gate(T,a,J,p)
        assert r==702 and g
        rank.append(r)
        prodg=prodg*g%p
    assert len(rank)==6 and prodg
    print(p,'six fixed first shared clocks; primitive-row/column guard product',prodg)
    print(p,'complete bidegree ranks',rank,'of 735; exact boundary dimension 33')
