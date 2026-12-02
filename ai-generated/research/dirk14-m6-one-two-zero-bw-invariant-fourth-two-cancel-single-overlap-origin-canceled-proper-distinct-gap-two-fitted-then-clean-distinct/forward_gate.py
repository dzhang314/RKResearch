#!/usr/bin/env python3
"""j=2, first fitted then distinct clean: exact Bezoutian degrees and full rank."""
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

def make_fixed(a,R,r,C,T,eta):
    S=R+(a,)
    def dsg(s):return prod(s-t for t in S if t not in (s,r))
    y={s:(s-r)*T[s]*I(C[s],r)*dsg(s) for s in R if s!=r}
    assert r in R
    y[a]=div((a-r)*T[r]*T[a]*dsg(a),eta)
    assert len(y)==5 and all(red(v) for v in y.values())
    return y

def standard(a,R,s):
    S=R+(a,); f=hull(R)
    T={t:I((0,)+f,t)%p for t in S}
    eta=a*val(f,a)%p
    assert all(T.values()) and eta
    C=lagrange((0,a)+R); B=lagrange(R); O=lagrange(S)
    d=make_fixed(a,R,s,C,T,eta)
    Z=nmod_poly([],p); t=nmod_poly([0,1],p)
    values=[]
    for k in (0,1):
        vl={w:T[w]*w**k if w==s else div(T[w]*w**k,d[w])*t for w in R}
        values.append([sum((B[w][i]*vl[w] for w in R),Z) for i in range(5)])
    m0,m1=(row[4] for row in values)
    assert (int(m0[0])*int(m1[1])-int(m0[1])*int(m1[0]))%p
    om=[m1*v-m0*w for v,w in zip(*values)]
    assert om[-1].is_zero() and all(g[0]==0 for g in om)
    o0=nmod_poly([int(g[1]) for g in om[:-1]],p)
    o1=nmod_poly([int(g[2]) for g in om[:-1]],p)
    assert o0.degree()==o1.degree()==3 and o0.gcd(o1).degree()==0
    M1=[[0]*k+[int(g[i]) for i in range(4)]+[0]*(2-k) for g in (o0,o1) for k in range(3)]
    assert nmod_mat(M1,p).rank()==6

    # Independent two-variable formula: synthetic difference of each
    # cubic followed by the exact cancellation in its Bezoutian.
    def quot(g):
        return [nmod_poly([int(g[j]) for j in range(i+1,4)],p) for i in range(3)]
    by=[o1*v-o0*w for v,w in zip(quot(o0),quot(o1))]
    assert all(g.degree()<=2 for g in by)
    IV={w:sum((b*div(w**(i+3),i+3)-a*b*div(w**(i+2),i+2)
              for i,b in enumerate(by)),Z)*div(1,T[w]) for w in S}
    D=[]
    for k in (4,5):
        D.append(o1*sum((O[w][k]*d[w]*IV[w] for w in S if w!=s),Z)-o0*O[s][k]*IV[s])
    assert all(g.degree()==5 for g in D) and D[0].gcd(D[1]).degree()==0
    X=[[0]*k+[int(g[i]) for i in range(6)]+[0]*(4-k) for g in D for k in range(5)]
    return nmod_mat(X,p).rank()

def direct_matrix(a,R,s):
    S=R+(a,);f=hull(R)
    T={t:I((0,)+f,t) for t in S};eta=a*val(f,a)
    assert all(red(v) for v in T.values()) and red(eta)
    C=cards_direct((0,a)+R); B=cards_direct(R); O=cards_direct(S)
    d=make_fixed(a,R,s,C,T,eta)
    v0=[[T[s]*s**k*x for x in B[s]] for k in (0,1)]
    v1=[[sum(F(T[t]*t**k,d[t])*B[t][i] for t in R if t!=s)
          for i in range(5)] for k in range(2)]
    A,C0=(v[4] for v in v0)
    B0,D=(v[4] for v in v1)
    assert red(A*D-C0*B0)
    o0=[C0*x+D*y-A*z-B0*w for x,y,z,w in zip(v1[0],v0[0],v1[1],v0[1])]
    o1=[D*x-B0*y for x,y in zip(*v1)]
    assert o0[-1]==o1[-1]==0 and red(o0[-2]) and red(o1[-2])
    o0=o0[:-1];o1=o1[:-1]
    M1=[[0]*k+g+[0]*(2-k) for g in (o0,o1) for k in range(3)]
    assert rank2(M1)==6
    # Exact antisymmetric-pair formula for the two-cubic Bezoutian:
    # sum over i>j and k< i-j of (o0_i o1_j-o1_i o0_j) x^(i-1-k) r^(j+k).
    IV={t:[F(0)]*3 for t in S}
    for i in range(1,4):
        for j in range(i):
            d0=o0[i]*o1[j]-o1[i]*o0[j]
            for k in range(i-j):
                m=i-1-k; l=j+k
                for t in S:
                    v=F(t**(m+3),m+3)-F(a*t**(m+2),m+2)
                    IV[t][l]+=F(d0*v,T[t])
    Df=[]
    for k in (4,5):
        Q=[sum(d[t]*O[t][k]*IV[t][i] for t in S if t!=s) for i in range(3)]
        U=[O[s][k]*x for x in IV[s]]
        g=[v-w for v,w in zip(pmul(o1,Q),pmul(o0,U))]
        assert red(g[-1])
        Df.append(g)
    X=[[0]*k+f+[0]*(4-k) for f in Df for k in range(5)]
    return rank2(X)

for p in (1237,1361,202751,202987):
    assert p>13 and 429%p and all(p%d for d in range(2,isqrt(p)+1))
    roots=tuple(t for t in range(p) if val(D,t)%p==0)
    assert len(roots)==6 and 0 not in roots and 1 not in roots
    assert tuple(red(429*c) for c in hull(roots))==tuple(c%p for c in D)
    for a in roots:
        R=tuple(t for t in roots if t!=a)
        for s in R:
            assert (direct_matrix if direct else standard)(a,R,s)==10,(p,a,s)
    print(p,"30 fixed a,s; affine-line determinant; cubic coprimality rank 6; degree-five padded rank 10")
