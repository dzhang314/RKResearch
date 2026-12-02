#!/usr/bin/env python3
"""Represented star-ideal rank versus independent expanded exact arithmetic."""
from fractions import Fraction as F
from functools import cache
from itertools import combinations
from math import comb, isqrt, prod
from sys import argv

assert argv[1:] in ([],["direct"])
direct=argv[1:]==["direct"]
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

@cache
def mons(n,d):
    if n==1: return ((d,),)
    return tuple((k,)+a for k in range(d+1) for a in mons(n-1,d-k))

@cache
def plus(a,b): return tuple(x+y for x,y in zip(a,b))

def units(n):
    return tuple(tuple(int(a==b) for a in range(n)) for b in range(n))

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

def expand(a,b):
    c={}
    for i,x in a.items():
        for j,y in b.items():
            k=plus(i,j)
            c[k]=c.get(k,0)+x*y
    return c

def tests(j):
    for r in (5,6):
        for v in range(r+2-j):
            for k in range(r+3-j,5):
                yield r,v,k

def standard(rho,R,j):
    n=9-j
    f=hull(R)
    T={t:I((0,)+f,t)%p for t in R}
    assert all(T.values())
    L={t:tuple(div(a,prod(t-s for s in R if s!=t))
               for a in hull(tuple(s for s in R if s!=t))) for t in R}
    cols=tuple((s,a) for s in R for a in mons(n,3))
    U=units(n)
    idx={a:i for i,a in enumerate(cols)}
    gen=[]
    for r,v,k in tests(j):
        s0=hull((0,) if r==5 else (0,rho))
        d={s:{t:div(L[t][k]*I(pmul(s0,L[s]),t)*T[s]*s**v,
                    T[t]*val(s0,s)) for t in R} for s in R}
        g={(s,a):sum(d[s][t]*pow(t,h,p) for t in R)%p
           for s in R for h,a in enumerate(U)}
        gen.append(g)
    assert len(gen)==(7 if j==6 else 3)
    for s in R[:-1]:
        d=R[-1]
        gen.append({(t,a):((pow(s,h,p) if t==s else -pow(d,h,p) if t==d else 0)%p)
                    for t in R for h,a in enumerate(U)})
    M=[]
    for g in gen:
        for b in mons(n,2):
            row=[0]*len(idx)
            for (s,a),v in g.items(): row[idx[s,plus(a,b)]]=v
            M.append(row)
    dim=len(cols)
    assert rank1(M)==dim==(50 if j==6 else 20), (p,rho,j)
    return dim-4*len(mons(n,2))

def direct_matrix(rho,R,j):
    n=9-j
    T={t:I((0,)+hull(R),t) for t in R}
    assert all(red(x) for x in T.values())
    U=units(n)
    A={t:dict(zip(U,(t**a for a in range(n)))) for t in R}
    J={}
    for t in R:
        g={(0,)*n:1}
        for s in R:
            if s!=t: g=expand(g,A[s])
        J[t]=g
    outr=cards_direct(R)
    gs=[]
    terms4=mons(n,4)
    for r in (5,6):
        anchors=(0,) if r==5 else (0,rho)
        inc=cards_direct(anchors+R)
        for v in range(r+2-j):
            # Expand the input, then integrate each actual coefficient
            # polynomial, without using the represented gate matrix.
            P={a:tuple(sum(T[t]*t**v*J[t].get(a,0)*inc[t][i] for t in R)
                       for i in range(r+1)) for a in terms4}
            read={
                t: expand(A[t],{a:div(I(P[a],t),T[t]) for a in terms4})
                for t in R}
            for k in range(r+3-j,5):
                gs.append({a:sum(outr[t][k]*read[t].get(a,0) for t in R)
                           for a in mons(n,5)})
    assert len(gs)==(7 if j==6 else 3)
    rows=[]
    terms7=mons(n,7)
    idx={a:i for i,a in enumerate(terms7)}
    for g in gs:
        for b in mons(n,2):
            row=[F(0)]*len(terms7)
            for a,x in g.items(): row[idx[plus(a,b)]]=x
            rows.append(row)
    dim=rank2(rows)
    assert dim==5*len(mons(n,3))-4*len(mons(n,2)), (p,rho,j)
    return dim

for p in (1237,1361,202751,202987):
    assert p>13 and 429%p and all(p%d for d in range(2,isqrt(p)+1))
    roots=tuple(t for t in range(p) if val(D,t)%p==0)
    assert len(roots)==6 and 0 not in roots and 1 not in roots
    assert tuple(red(429*a) for a in hull(roots))==tuple(a%p for a in D)
    vals={6:[],7:[]}
    for rho in roots:
        R=tuple(t for t in roots if t!=rho)
        for j in (6,7):
            vals[j].append((direct_matrix if direct else standard)(rho,R,j))
    assert vals=={6:[26]*6,7:[8]*6}
    print(p,"all six fixed choices: degree-seven ideal-image ranks j=6/j=7",26,8)
