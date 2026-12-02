#!/usr/bin/env python3
"""The full fixed five-point top-coefficient tests and their four-point high subsets."""
from fractions import Fraction as Q
from itertools import combinations,permutations
from math import comb,isqrt,prod
from sys import argv
assert argv[1:] in ([],['direct'])
direct=argv[1:]==['direct']
D=(1,-27,225,-825,1485,-1287,429)
L6=tuple((-1)**(6-k)*comb(6,k)*comb(6+k,k) for k in range(7))
L7=tuple((-1)**(7-k)*comb(7,k)*comb(7+k,k) for k in range(8))
HL=tuple(sum((-1)**(n-k)*comb(n,k)*comb(n+k,k) for n in (6,7) if k<=n)
         for k in range(8))
ij=tuple(combinations(range(4),2))
def ev(f,x):
    y=0
    for a in reversed(f): y=y*x+a
    return y
def hull(xs):
    if direct:
        n=len(xs)
        return tuple((-1)**(n-k)*sum(prod(S) for S in combinations(xs,n-k)) for k in range(n+1))
    f=(1,)
    for a in xs:
        f=tuple(((f[i-1] if i else 0)-a*(f[i] if i<len(f) else 0))%p
                for i in range(len(f)+1))
    return f
def I(f,x):
    return sum(Q(c*x**(i+1),i+1) for i,c in enumerate(f)) if direct else \
        sum(c*pow(x,i+1,p)*pow(i+1,-1,p) for i,c in enumerate(f))%p
def red(x):
    x=Q(x)
    assert x.denominator%p
    return x.numerator*pow(x.denominator,-1,p)%p
def div(x,y):
    assert red(y)
    return Q(x,y) if direct else x*pow(y%p,-1,p)%p
def lag(xs,t):
    f=hull(tuple(a for a in xs if a!=t)); e=ev(f,t)
    return tuple(div(c,e) for c in f)
def interp(xs,ys):
    n=len(xs)
    if not direct:
        ls=tuple(lag(xs,t) for t in xs)
        return tuple(sum(y*a[i] for y,a in zip(ys,ls))%p for i in range(n))
    M=[[Q(x**i) for i in range(n)]+[Q(y)] for x,y in zip(xs,ys)]
    for i in range(n):
        j=next(r for r in range(i,n) if M[r][i]); M[i],M[j]=M[j],M[i]
        a=M[i][i]; M[i]=[c/a for c in M[i]]
        for j in range(n):
            if i!=j:
                a=M[j][i]; M[j]=[x-a*y for x,y in zip(M[j],M[i])]
    return tuple(r[-1] for r in M)
def norm(g,F):
    C=[[int(i==j+1) if j<3 else -red(div(F[i],F[4])) for j in range(4)]
       for i in range(4)]
    if direct:
        U=[[int(i==j) for i in range(4)] for j in range(4)]
        Cc=list(zip(*C))
        def wedge(v,w):
            return tuple(v[i]*w[j]-v[j]*w[i] for i,j in ij)
        S=list(zip(*(tuple(a+b for a,b in zip(wedge(Cc[k],U[l]),wedge(U[k],Cc[l])))
                      for k,l in ij)))
        P=list(zip(*(wedge(Cc[k],Cc[l]) for k,l in ij)))
    else:
        S=[[C[i][k]*(j==l)-C[j][k]*(i==l)+(i==k)*C[j][l]-(j==k)*C[i][l]
            for k,l in ij] for i,j in ij]
        P=[[C[i][k]*C[j][l]-C[i][l]*C[j][k] for k,l in ij] for i,j in ij]
    A=[[(g[2]*(i==j)-g[1]*S[i][j]+g[0]*P[i][j])%p for j in range(6)] for i in range(6)]
    if direct:
        return sum((-1)**sum(q[i]>q[j] for i in range(6) for j in range(i+1,6))*
                   prod(A[i][q[i]] for i in range(6)) for q in permutations(range(6)))%p
    ans=1
    for i in range(6):
        j=next((r for r in range(i,6) if A[r][i]%p),None)
        if j is None: return 0
        if i!=j:
            A[i],A[j]=A[j],A[i]; ans=-ans
        ans=ans*A[i][i]%p
        for j in range(i+1,6):
            s=A[j][i]*pow(A[i][i],-1,p)%p
            A[j]=[(x-s*y)%p for x,y in zip(A[j],A[i])]
    return ans%p
def quotient_norm(F,delta):
    C=[[int(i==j+1) if j<3 else -red(div(F[i],F[4])) for j in range(4)]
       for i in range(4)]
    C2=[[sum(C[i][k]*C[k][j] for k in range(4)) for j in range(4)] for i in range(4)]
    A=[[(delta[0]*(i==j)+delta[1]*C[i][j]+delta[2]*C2[i][j])%p
        for j in range(4)] for i in range(4)]
    if direct:
        return sum((-1)**sum(q[i]>q[j] for i in range(4) for j in range(i+1,4))*
                   prod(A[i][q[i]] for i in range(4)) for q in permutations(range(4)))%p
    out=1
    for i in range(4):
        j=next((k for k in range(i,4) if A[k][i]),None)
        if j is None: return 0
        if i!=j:
            A[i],A[j]=A[j],A[i]; out=-out
        out=out*A[i][i]%p
        for j in range(i+1,4):
            z=A[j][i]*pow(A[i][i],-1,p)%p
            A[j]=[(x-z*y)%p for x,y in zip(A[j],A[i])]
    return out%p
def homogeneous(F,n,d):
    return sum(red(c)*n**i*d**(4-i) for i,c in enumerate(F))%p
for p in (1237,1361,202751,202987):
    assert 429%p and p>13 and all(p%i for i in range(2,isqrt(p)+1))
    root=tuple(x for x in range(p) if ev(D,x)%p==0)
    assert len(root)==6 and 0 not in root and 1 not in root
    assert tuple(429*c%p for c in hull(root))==tuple(c%p for c in D)
    grid=(0,1)+root
    beta={t:I(lag(grid,t),1) for t in grid}
    a5=[]; a6=[]; a7=[]; a8=[]; n9=[]; n10=[]; rest=[]
    for rho in root:
        R=tuple(x for x in root if x!=rho)
        f=hull(R); TP=(0,)+f
        S=tuple(x-y for x,y in zip(f+(0,),TP))
        T={x:I(TP,x) for x in (rho,)+R}
        Sv={x:I(S,1)-I(S,x) for x in R}
        assert red(ev(f,rho)) and all(red(a) for a in T.values())
        F=interp(R,tuple(-beta[x]*prod(x-y for y in R if x!=y)*T[x]*Sv[x] for x in R))
        assert red(F[4]) and all(red(ev(F,x)) for x in R)
        G=[div(T[t],t*(t-rho)*ev(F,t)) for t in R]
        g=[red(interp(R,[t**k*v for t,v in zip(R,G)])[4]) for k in range(3)]
        n5=homogeneous(F,g[1],g[0])
        n6=norm(g,F)
        assert n5 and n6
        a5.append(n5); a6.append(n6)
        HV=[div(ev(HL,t),T[t]) for t in R]
        U=[interp(R,[t**k*v for t,v in zip(R,HV)]) for k in range(3)]
        a=red(U[0][3]); b=red(U[0][4]); c=red(U[1][3]); d=red(U[1][4])
        det=(a*d-b*c)%p
        assert det
        n9.append(det)
        gate=homogeneous(F,d,b)
        assert gate
        n10.append(gate)
        g0,g1,g2=(red(v[4]) for v in U)
        x0=homogeneous(F,g2,g1)
        xr=homogeneous(F,(g2-rho*g1)%p,(g1-rho*g0)%p)
        V=[]
        for L in (L6,L7):
            v=[div(ev(L,t),T[t]) for t in R]
            V.append([tuple(map(red,interp(R,[t**k*z for t,z in zip(R,v)])))
                      for k in range(2)])
        a,b=V
        e8=(a[0][2]*b[0][3]-a[0][3]*b[0][2])%p
        be8=(a[1][3]*b[1][4]-a[1][4]*b[1][3])%p
        pa=(a[1][3],-a[0][3]); qa=(a[1][4],-a[0][4])
        pb=(b[1][3],-b[0][3]); qb=(b[1][4],-b[0][4])
        Dlt=[sum(pa[i]*qb[k-i]-pb[i]*qa[k-i] for i in range(2) if 0<=k-i<2)%p
             for k in range(3)]
        e7=quotient_norm(F,Dlt)
        row=(xr,x0,e8,be8,e7)
        assert all(row)
        rest.append(row)
        for o in R:
            W=tuple(t for t in R if t!=o)
            G=[div(ev(HL,t),T[t]) for t in W]
            gg=interp(W,G)
            kk=interp(W,[t*q for t,q in zip(W,G)])
            n7=homogeneous(F,red(kk[3]),red(gg[3]))
            n8=red(gg[2]) or red(gg[3])
            assert n7 and n8
            a7.append(n7); a8.append(n8)
    assert [len(a) for a in (a5,a6,a7,a8)]==[6,6,30,30]
    print(p,"linear/pair five-site and homogeneous/affine four-site guards",
          *(prod(a)%p for a in (a5,a6,a7,a8)))

    assert len(n9)==len(n10)==6
    print(p,"balanced late affine-rank and Mobius denominator guards",prod(n9)%p,prod(n10)%p)

    assert len(rest)==6
    print(p,"canceled-core specialized high guards",*(prod(a)%p for a in zip(*rest)))
