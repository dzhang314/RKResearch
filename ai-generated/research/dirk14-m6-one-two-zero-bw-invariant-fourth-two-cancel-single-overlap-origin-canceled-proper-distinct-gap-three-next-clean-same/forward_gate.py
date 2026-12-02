#!/usr/bin/env python3
"""j=3, same clean successor, then true second raw: padded rank eight."""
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
    S=R+(a,); f=hull(R)
    T={s:I((0,)+f,s)%p for s in S}
    eta=a*val(f,a)%p
    assert all(T.values()) and eta
    C=lagrange((0,a)+R); B=lagrange(R); O=lagrange(S)
    yy={s:((s-a)*T[s]*I(C[s],a)*prod(s-t for t in R if s!=t))%p for s in R}
    assert all(yy.values())
    line=[sum(div(s**k*T[s],yy[s])*B[s][4] for s in R)%p for k in (0,1)]
    assert any(line)
    u=(line[1],-line[0])
    om=[sum(div(val(u,s)*T[s],yy[s])*B[s][i] for s in R)%p for i in range(5)]
    assert om[-1]==0
    prim={s:div(I((0,)+tuple(om[:-1]),s),T[s]) for s in S}
    b=O[a][5]*prim[a]%p
    assert b
    y_a=-div(sum(O[s][5]*yy[s]*prim[s] for s in R),b)%p
    assert y_a
    yy[a]=y_a
    PV=[]
    for v in range(5):
        P=[sum(div(T[s]*s**v,yy[s])*C[s][i] for s in R)%p for i in range(7)]
        ev={s:div(yy[s]*I(P,s),T[s]) for s in S}
        PV.append(nmod_poly([sum(ev[s]*O[s][i] for s in S)%p for i in range(6)],p))
    x=nmod_poly([0,1],p)
    Bv=[]
    for i in range(4):
        Q,R_=divmod(PV[i+1]-a*PV[i],x-a)
        assert R_.is_zero() and Q.degree()<=4
        Bv.append(Q)
    H=[Bv[i+1]-x*Bv[i] for i in range(3)]
    assert all(g.degree()==5 for g in H)
    X=[[0]*k+[int(g[i]) for i in range(6)]+[0]*(2-k) for k in range(3) for g in H]
    return nmod_mat(X,p).rank()

def direct_matrix(a,R):
    S=R+(a,);f=hull(R)
    T={s:I((0,)+f,s) for s in S}
    eta=a*val(f,a)
    assert all(red(q) for q in T.values()) and red(eta)
    C=cards_direct((0,a)+R); B=cards_direct(R); O=cards_direct(S)
    fder={s:sum(i*f[i]*s**(i-1) for i in range(1,6)) for s in R}
    yy={s:(s-a)*T[s]*I(C[s],a)*fder[s] for s in R}
    assert all(red(v) for v in yy.values())
    # Direct rational columns of the two possible Omega fits.
    columns=[[sum(F(T[s]*s**v,yy[s])*B[s][i] for s in R) for i in range(5)] for v in range(2)]
    r0,r1=(col[4] for col in columns)
    assert red(r0) or red(r1)
    om=[r1*b-r0*c for b,c in zip(*columns)]
    assert om[-1]==0
    prim=tuple(I((0,)+tuple(om[:-1]),s) for s in S)
    beta=F(prim[-1]*O[a][5],T[a])
    assert red(beta)
    q=-F(sum(F(yy[s]*prim[i]*O[s][5],T[s]) for i,s in enumerate(R)),beta)
    assert red(q)
    yy[a]=q
    polys=[]
    for v in range(5):
        P=[sum(F(T[s]*s**v,yy[s])*C[s][i] for s in R) for i in range(7)]
        Jv=[F(yy[t]*I(P,t),T[t]) for t in S]
        polys.append([sum(k*O[t][i] for t,k in zip(S,Jv)) for i in range(6)])
    Bv=[]
    for v in range(4):
        raw=[x-a*y for x,y in zip(polys[v+1],polys[v])]
        Q=[F(0)]*5
        # Literal exact synthetic division by the characteristic-zero linear factor.
        for i in range(5,0,-1):
            Q[i-1]=raw[i]
            raw[i-1]+=a*Q[i-1]
        assert raw[0]==0
        Bv.append(Q)
    H=[]
    for i in range(3):
        H.append([x-y for x,y in zip(Bv[i+1]+[0],[0]+Bv[i])])
    assert all(red(g[-1]) for g in H)
    X=[[0]*k+g+[0]*(2-k) for g in H for k in range(3)]
    return rank2(X)

for p in (1237,1361,202751,202987):
    assert p>13 and 429%p and all(p%d for d in range(2,isqrt(p)+1))
    roots=tuple(t for t in range(p) if val(D,t)%p==0)
    assert len(roots)==6 and 0 not in roots and 1 not in roots
    assert tuple(red(429*c) for c in hull(roots))==tuple(c%p for c in D)
    for a in roots:
        R=tuple(t for t in roots if t!=a)
        assert (direct_matrix if direct else standard)(a,R)==8,(p,a)
    print(p,"6 true shared-successor fibres; nonzero calibration slopes and sample; next-raw rank 8 of 8")
