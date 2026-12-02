#!/usr/bin/env python3
"""Exact degree-five spectral gate and true next-raw rank-40 exclusion."""
from fractions import Fraction as F
from functools import cache
from itertools import combinations, permutations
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

def determinant_rows(M):
    # char-zero stock proof uses fixed algebra; this computes its
    # reduced coefficients by a separate explicit Leibniz route.
    n=len(M)
    value=[0]* (n+1)
    for pi in permutations(range(n)):
        sgn=(-1)**sum(pi[i]>pi[j] for i in range(n) for j in range(i+1,n))
        row=(1,)
        for i in range(n):
            row=pmul(row,M[i][pi[i]])
        for j,c in enumerate(row):
            value[j]=(value[j]+sgn*c)%p
    return tuple(value)

def adj_flint(M,P):
    # Horner form of adj(lambda I - M)e_0 from Cayley-Hamilton.
    e=(1,0,0,0,0)
    H=list(e)
    Z=[(x,) for x in H]
    for k in range(4,0,-1):
        H=[(sum(M[i][j]*H[j] for j in range(5))+int(P[k])*e[i])%p
           for i in range(5)]
        Z=[(H[i],)+Z[i] for i in range(5)]
    assert all((sum(M[i][j]*H[j] for j in range(5))+int(P[0])*e[i])%p==0
               for i in range(5))
    return [nmod_poly(list(z),p) for z in Z]

def standard(a,R):
    t5=R+(a,)
    f=hull(R)
    eta=a*val(f,a)%p
    T={t:I((0,)+f,t)%p for t in t5}
    assert all(T.values()) and eta
    Cr=lagrange(R)
    Co=lagrange(t5)
    Ci=lagrange((0,a)+R)
    H0={(s,t):div(T[s]*I(Ci[s],t),T[t]) for s in R for t in t5}
    M=[[prod(s-v for v in R if v!=s)*
        (Co[t][5]*H0[s,t]+Co[a][5]*val(Cr[t],a)*H0[s,a])%p for t in R]
       for s in R]
    P=nmod_mat(M,p).charpoly()
    assert P.degree()==5 and P[5]==1
    assert P.gcd(P.derivative()).degree()==0
    Y=adj_flint(M,P)
    J=[prod(Y[k] for k in range(5) if k!=j)%P for j in range(5)]
    D5=J[0]*Y[0]%P
    assert P.gcd(D5).degree()==0
    Z=nmod_poly([],p)
    ap=[sum((Cr[s][k]*v for s,v in zip(R,Y)),Z)%P for k in range(5)]
    aa=sum((a**k*v for k,v in enumerate(ap)),Z)%P
    assert P.gcd(aa).degree()==0
    PV=[]
    for v in range(4):
        ev={t:(Y[i]*sum((s**v*H0[s,t]*g for s,g in zip(R,J)),Z))%P
            for i,t in enumerate(R)}
        PV.append([sum((Cr[t][k]*ev[t] for t in R),Z)%P for k in range(5)])
    H=[]
    for v in range(3):
        P0=[Z]+PV[v]; P1=PV[v+1]+[Z]
        rest=[a*ap[0]]+[a*ap[k]-ap[k-1] for k in range(1,5)]+[-ap[-1]]
        H.append([(aa*eta*(x-y)+D5*a**v*T[a]*z)%P for x,y,z in zip(P1,P0,rest)])
    rows=[]
    for h in H:
        for k in range(3):
            for j in range(5):
                w=nmod_poly([0]*j+[1],p)
                row=[0]*40
                for i,t in enumerate(h):
                    r=w*t%P
                    for e,x in enumerate(r): row[5*(i+k)+e]=int(x)
                rows.append(row)
    assert len(rows)==45
    return nmod_mat(rows,p).rank()

def direct_matrix(a,R):
    t5=R+(a,)
    f=hull(R)
    T={t:I((0,)+f,t) for t in t5}
    eta=a*val(f,a)
    assert all(red(x) for x in T.values()) and red(eta)
    # Independent rational Vandermonde for all three card banks.
    vr=cards_direct(R)
    vi=cards_direct((0,a)+R)
    vo=cards_direct(t5)
    fder={s:prod(s-t for t in R if t!=s) for s in R}
    # Each column is the literal transform of one eigen-sample unit.
    M=[]
    for s in R:
        pol=tuple(T[s]*k for k in vi[s])
        m=[]
        for t in R:
            primitive=[val(vr[t],r)*div(I(pol,r),T[r]) for r in t5]
            m.append(red(fder[s]*sum(vo[r][5]*v for r,v in zip(t5,primitive))))
        M.append(m)
    matp=[[(-v,int(i==j)) for j,v in enumerate(r)] for i,r in enumerate(M)]
    P=determinant_rows(matp)
    assert len(P)==6 and P[-1]==1

    zero=(0,)*5; unit=(1,0,0,0,0)
    def reduce(row):
        r=[red(x) for x in row]
        for d in range(len(r)-1,4,-1):
            c=r[d]
            for k in range(5):
                r[d-5+k]=(r[d-5+k]-c*P[k])%p
        return tuple((r+[0]*5)[:5])
    def plus(u,v):return tuple((x+y)%p for x,y in zip(u,v))
    def minus(u,v):return tuple((x-y)%p for x,y in zip(u,v))
    def scale(u,c):return tuple(x*red(c)%p for x in u)
    def mul(u,v):return reduce(pmul(u,v))
    def total(arr):
        s=zero
        for x in arr: s=plus(s,x)
        return s
    def guard(q):
        # Unit test via a multiplication determinant, not polynomial gcd.
        return rank1([reduce((0,)*k+tuple(q)) for k in range(5)])==5
    assert guard(tuple(P[i]*i%p for i in range(1,6)))
    # Independent concrete 4×4 cofactor determinants.
    yy=[scale(reduce(determinant_rows([[matp[i][j] for j in range(5) if j!=k]
                                       for i in range(1,5)])),(-1)**k)
        for k in range(5)]
    assert all(total(scale(yy[j],M[i][j]) for j in range(5))==reduce((0,)+yy[i])
               for i in range(5))
    def times(arr):
        z=unit
        for x in arr:z=mul(z,x)
        return z
    D5=times(yy)
    assert guard(D5)
    J=[times(yy[k] for k in range(5) if k!=j) for j in range(5)]
    ap=[total(scale(yy[j],vr[s][i]) for j,s in enumerate(R)) for i in range(5)]
    aa=total(scale(q,a**i) for i,q in enumerate(ap))
    assert guard(aa)

    V=[]
    for v in range(4):
        # Construct the cleared scalar A-input coefficient by coefficient,
        # then integrate each rational coefficient in the spectral basis.
        polys=[tuple(sum(T[s]*s**v*J[j][ell]*vi[s][i] for j,s in enumerate(R))
                     for i in range(7)) for ell in range(5)]
        reads=[mul(yy[j],tuple(red(div(I(poly,t),T[t])) for poly in polys))
               for j,t in enumerate(R)]
        V.append([total(scale(reads[j],vr[t][i]) for j,t in enumerate(R))
                  for i in range(5)])
    H=[]
    for v in range(3):
        coeff=[]
        for i in range(6):
            cur=V[v+1][i] if i<5 else zero
            sh=V[v][i-1] if i else zero
            r=scale(ap[i],a) if i<5 else zero
            s=ap[i-1] if i else zero
            coeff.append(plus(mul(scale(aa,eta),minus(cur,sh)),
                              mul(scale(D5,a**v*T[a]),minus(r,s))))
        H.append(coeff)
    # Explicit x-major row arrays with a reverse choice of pivots.
    rows=[]
    for j in range(5):
        for k in range(3):
            for h in H:
                coef=[zero]*k+[reduce((0,)*j+q) for q in h]+[zero]*(2-k)
                rows.append([a for q in coef for a in q])
    assert len(rows)==45 and all(len(r)==40 for r in rows)
    return rank2(rows)

for p in (1237,1361,202751,202987):
    assert p>13 and 429%p and all(p%d for d in range(2,isqrt(p)+1))
    roots=tuple(t for t in range(p) if val(D,t)%p==0)
    assert len(roots)==6 and 0 not in roots and 1 not in roots
    assert tuple(red(429*c) for c in hull(roots))==tuple(c%p for c in D)
    for a in roots:
        R=tuple(t for t in roots if t!=a)
        assert (direct_matrix if direct else standard)(a,R)==40,(p,a)
    print(p,"6 fixed assignments; squarefree quintic and adjugate guards; next-raw rank 40 of 40")
