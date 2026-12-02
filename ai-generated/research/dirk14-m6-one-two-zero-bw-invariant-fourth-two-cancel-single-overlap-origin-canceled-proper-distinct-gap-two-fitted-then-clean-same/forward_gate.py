#!/usr/bin/env python3
"""j=2, first fitted then same clean: fixed cubic and quartic have full padded rank."""
from fractions import Fraction as F
from functools import cache
from itertools import combinations
from math import isqrt, prod
from sys import argv

assert argv[1:] in ([],["direct"])
direct=argv[1:]==["direct"]
if not direct:
    from flint import nmod_mat, nmod_poly
D=(1,-27,225,-825,1485,-1287,429)

def red(x):
    x=F(x)
    assert x.denominator%p
    return x.numerator*pow(x.denominator,-1,p)%p

def div(a,b):
    assert red(b)
    return F(a,b) if direct else a*pow(b%p,-1,p)%p

def val(f,x):
    y=0
    for a in f[::-1]: y=x*y+a
    return y

def pmul(a,b):
    return tuple(sum(a[k]*b[i-k] for k in range(len(a)) if 0<=i-k<len(b))
                 for i in range(len(a)+len(b)-1))

def hull(xs):
    if direct:
        n=len(xs)
        return tuple((-1)**(n-i)*sum(prod(c) for c in combinations(xs,n-i))
                     for i in range(n+1))
    g=(1,)
    for x in xs: g=tuple(a%p for a in pmul(g,(-x,1)))
    return g

def I(g,x):
    return sum(div(a*x**(i+1),i+1) for i,a in enumerate(g))

def rank1(M):
    X=[[red(c) for c in row] for row in M]
    k=0
    for j in range(len(X[0])):
        i=next((i for i in range(k,len(X)) if X[i][j]),None)
        if i is None: continue
        X[i],X[k]=X[k],X[i]
        xi=X[k]
        z=pow(xi[j],-1,p)
        for i in range(k+1,len(X)):
            xi2=X[i]
            c=xi2[j]*z%p
            if c: X[i]=[(a-c*b)%p for a,b in zip(xi2,xi)]
        k+=1
        if k==len(X): break
    return k

def rank2(M):
    basis={}
    for col in M:
        col=[red(x) for x in col]
        while True:
            # Right-most terms first, distinct from forward Gaussian above.
            i=next((i for i in range(len(col)-1,-1,-1) if col[i]),None)
            if i is None: break
            if i in basis:
                c=col[i]; row=basis[i]
                col=[(a-c*b)%p for a,b in zip(col,row)]
            else:
                inv=pow(col[i],-1,p)
                basis[i]=[a*inv%p for a in col]
                break
    return len(basis)

@cache
def cards_direct(xs):
    n=len(xs)
    # All simultaneous unit solves against the rational Vandermonde.
    E=[[F(t**i) for i in range(n)]+[F(int(k==j)) for j in range(n)]
       for k,t in enumerate(xs)]
    for i in range(n):
        k=next(k for k in range(i,n) if E[k][i])
        E[k],E[i]=E[i],E[k]
        a=E[i][i]
        E[i]=[x/a for x in E[i]]
        for k in range(n):
            if k!=i:
                a=E[k][i]
                E[k]=[x-a*y for x,y in zip(E[k],E[i])]
    cards=dict(zip(xs,zip(*(row[n:] for row in E))))
    for c in cards.values():
        for a in c: red(a)
    return cards

def lagrange(samples):
    return {s:tuple(div(x,prod(s-t for t in samples if t!=s))
                    for x in hull(tuple(t for t in samples if t!=s)))
            for s in samples}

def standard(a,R):
    S=R+(a,);f=hull(R)
    T={s:I((0,)+f,s)%p for s in S}
    eta=a*val(f,a)%p
    assert all(T.values()) and eta
    C=lagrange((0,a)+R); B=lagrange(R); O=lagrange(S)
    d={s:(s-a)*T[s]*I(C[s],a)*prod(s-t for t in R if t!=s)%p for s in R}
    assert all(d.values())
    rl=[sum(div(s**k*T[s],d[s])*B[s][4] for s in R)%p for k in (0,1)]
    assert any(rl)
    u=(rl[1],-rl[0])
    om=[sum(div(val(u,s)*T[s],d[s])*B[s][i] for s in R)%p for i in range(5)]
    assert om[-1]==0 and om[-2]
    om=om[:-1]
    Z=nmod_poly([],p)
    F0=nmod_poly(om,p)
    Q=[nmod_poly(om[i+1:],p) for i in range(3)]
    P_r=[Z,-a*Q[0],Q[0]-a*Q[1],Q[1]-a*Q[2],Q[2]]
    IV={s:sum((w*div(s**(i+1),i+1) for i,w in enumerate(P_r)),Z)*div(1,T[s])
        for s in S}
    A=[sum((O[s][k]*d[s]*IV[s] for s in R),Z) for k in (4,5)]
    D=A[0]*(O[a][5]*IV[a])-A[1]*(O[a][4]*IV[a])
    assert F0.degree()==3 and D.degree()==4 and F0.gcd(D).degree()==0
    X=[[0]*k+[int(F0[j]) for j in range(4)]+[0]*(3-k) for k in range(4)]
    X += [[0]*k+[int(D[j]) for j in range(5)]+[0]*(2-k) for k in range(3)]
    return nmod_mat(X,p).rank()

def direct_matrix(a,R):
    S=R+(a,);f=hull(R)
    T={s:I((0,)+f,s) for s in S}; eta=a*val(f,a)
    assert all(red(x) for x in T.values()) and red(eta)
    C=cards_direct((0,a)+R); B=cards_direct(R); O=cards_direct(S)
    d={s:(s-a)*T[s]*I(C[s],a)*sum(i*f[i]*s**(i-1) for i in range(1,6)) for s in R}
    assert all(red(v) for v in d.values())
    cols=[[sum(F(T[s]*s**k,d[s])*B[s][j] for s in R) for j in range(5)] for k in range(2)]
    w0,w1=(c[4] for c in cols)
    assert red(w0) or red(w1)
    omit=[w1*x-w0*y for x,y in zip(*cols)]
    assert omit[-1]==0 and red(omit[-2])
    om=omit[:-1]
    Rv={}
    for t in S:
        # Literal two-variable difference quotient, integrated as a power sum.
        Rv[t]=[sum(F(om[k]*(F(t**(k-j+2),k-j+2)-F(a*t**(k-j+1),k-j+1)),T[t])
                   for k in range(j+1,4)) for j in range(3)]
    a4,a5=([sum(O[s][m]*d[s]*Rv[s][j] for s in R) for j in range(3)] for m in (4,5))
    b4,b5=([O[a][m]*x for x in Rv[a]] for m in (4,5))
    dh=[x-y for x,y in zip(pmul(a4,b5),pmul(a5,b4))]
    assert red(dh[-1])
    X=[[0]*k+om+[0]*(3-k) for k in range(4)]
    X += [[0]*k+dh+[0]*(2-k) for k in range(3)]
    return rank2(X)

for p in (1237,1361,202751,202987):
    assert p>13 and 429%p and all(p%d for d in range(2,isqrt(p)+1))
    roots=tuple(t for t in range(p) if val(D,t)%p==0)
    assert len(roots)==6 and 0 not in roots and 1 not in roots
    assert tuple(red(429*c) for c in hull(roots))==tuple(c%p for c in D)
    for a in roots:
        R=tuple(t for t in roots if t!=a)
        assert (direct_matrix if direct else standard)(a,R)==7,(p,a)
    print(p,"6 fixed assignments; guarded cubic and quartic; padded rank 7 of 7")
