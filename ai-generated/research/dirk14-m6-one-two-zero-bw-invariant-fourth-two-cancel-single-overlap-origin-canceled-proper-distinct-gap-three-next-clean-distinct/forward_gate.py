#!/usr/bin/env python3
"""j=3, distinct clean successor: three divided quadratic minors."""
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

def standard(a,R,r):
    S=R+(a,); f=hull(R)
    T={s:I((0,)+f,s)%p for s in S}
    eta=a*val(f,a)%p
    assert all(T.values()) and eta
    C=lagrange((0,a)+R); B=lagrange(R); O=lagrange(S)
    fixed=make_fixed(a,R,r,C,T,eta)
    Z=nmod_poly([],p); one=nmod_poly([1],p); q=nmod_poly([0,1],p)
    Rw=[[],[],[]]
    for k in range(2):
        sample={s:(T[s]*s**k)*one if s==r else div(T[s]*s**k,fixed[s])*q for s in R}
        Om=[sum((sample[s]*B[s][i] for s in R),Z) for i in range(5)]
        Rw[0].append(Om[-1])
        Y={s:sum((Om[i]*div(s**(i+2),i+2) for i in range(5)),Z)*div(1,T[s])*
             (q if s==r else fixed[s]*one) for s in S}
        for i in (4,5):
            Rw[i-3].append(sum((Y[s]*O[s][i] for s in S),Z))
    minors=[Rw[i][0]*Rw[j][1]-Rw[i][1]*Rw[j][0] for i,j in combinations(range(3),2)]
    reduced=[]
    for d in minors:
        assert d.degree()==3 and d[0]==0
        m,z=divmod(d,q)
        assert z.is_zero() and m.degree()==2
        reduced.append(m)
    assert reduced[0].gcd(reduced[1]).gcd(reduced[2]).degree()==0
    X=[[0]*k+[int(d[j]) for j in range(3)]+[0]*(1-k)
       for k in range(2) for d in reduced]
    return nmod_mat(X,p).rank()

def direct_matrix(a,R,r):
    S=R+(a,); f=hull(R)
    T={s:I((0,)+f,s) for s in S}
    eta=a*val(f,a)
    assert all(red(x) for x in T.values()) and red(eta)
    C=cards_direct((0,a)+R); B=cards_direct(R); O=cards_direct(S)
    fixed=make_fixed(a,R,r,C,T,eta)
    rows=[[None,None] for _ in range(3)]
    for k in range(2):
        V0=tuple(T[r]*r**k*b for b in B[r])
        V1=tuple(sum(F(T[s]*s**k,fixed[s])*B[s][i] for s in R if s!=r)
                 for i in range(5))
        rows[0][k]=(V0[4],V1[4])
        pre={s:tuple(F(I((0,)+v,s),T[s]) for v in (V0,V1)) for s in S}
        reads={s:pmul(pre[s],(0,1) if s==r else (fixed[s],)) for s in S}
        for i in (4,5):
            rows[i-3][k]=tuple(sum(O[s][i]*(reads[s][j] if j<len(reads[s]) else 0)
                                   for s in S) for j in range(3))
    def sub(x,y):
        m=max(len(x),len(y))
        return tuple((x[i] if i<len(x) else 0)-(y[i] if i<len(y) else 0) for i in range(m))
    pol=[sub(pmul(rows[i][0],rows[j][1]),pmul(rows[i][1],rows[j][0]))
         for i,j in combinations(range(3),2)]
    for d in pol:
        # Confirm the universal exact cancellations on rational test representatives
        # independently, before reducing fixed entries used in the full rank test.
        assert d[0]==0 and all(z==0 for z in d[4:])
        assert red(d[3])
    X=[[0]*k+list(d[1:4])+[0]*(1-k) for d in pol for k in range(2)]
    return rank2(X)

for p in (1237,1361,202751,202987):
    assert p>13 and 429%p and all(p%d for d in range(2,isqrt(p)+1))
    roots=tuple(t for t in range(p) if val(D,t)%p==0)
    assert len(roots)==6 and 0 not in roots and 1 not in roots
    assert tuple(red(429*c) for c in hull(roots))==tuple(c%p for c in D)
    for a in roots:
        R=tuple(t for t in roots if t!=a)
        for r in R:
            assert (direct_matrix if direct else standard)(a,R,r)==4,(p,a,r)
    print(p,"30 ordered a,r; all signed calibration guards; three exact divided quadratics; padded rank 4 of 4")
