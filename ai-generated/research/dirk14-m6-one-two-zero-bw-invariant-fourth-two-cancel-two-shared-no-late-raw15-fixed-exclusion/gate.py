#!/usr/bin/env python3
"""Two literal cubic necessity gates for the actual three-receiver zero-weight raw."""
from fractions import Fraction as F
from itertools import permutations
from math import comb, isqrt, lcm, prod
from sys import argv

assert argv[1:] in ([],["direct"])
direct=bool(argv[1:])
D6=(1,-27,225,-825,1485,-1287,429)
assert tuple(sum((-1)**j*comb(k,j)*D6[k] for k in range(j,7))
             for j in range(7))==D6
def red(x):
    x=F(x)
    assert x.denominator%p
    return x.numerator*pow(x.denominator,-1,p)%p
def n(x): return F(x) if direct else x%p
def div(x,y):
    assert red(y)
    return F(x)/F(y) if direct else x*pow(y%p,-1,p)%p
def at(P,x):
    r=0
    for a in reversed(P): r=r*x+a
    return n(r)
def trim(a):
    r=[n(x) for x in a]
    while r and not r[-1]: r.pop()
    return tuple(r)
def add(*ps):
    return trim(sum(f[i] for f in ps if i<len(f)) for i in range(max(map(len,ps),default=0)))
def sc(f,a): return trim(v*a for v in f)
def mul(f,g):
    if not f or not g:return ()
    h=[0]*(len(f)+len(g)-1)
    for i,v in enumerate(f):
        for j,w in enumerate(g): h[i+j]+=v*w
    return trim(h)
def mm(*ps):
    h=(1,)
    for f in ps:h=mul(h,f)
    return h
def rem(f,g):
    assert not direct
    while len(f)>=len(g):
        k=len(f)-len(g)
        f=add(f,(0,)*k+sc(g,-div(f[-1],g[-1])))
    return f
def gcd(f,g):
    while g:f,g=g,rem(f,g)
    return sc(f,div(1,f[-1])) if f else ()
def det_mod(M):
    A=[list(v) for v in M]; d=1
    for j in range(len(A)):
        i=next((i for i in range(j,len(A)) if A[i][j]%p),None)
        if i is None:return 0
        if i!=j:A[i],A[j],d=A[j],A[i],-d
        d=d*A[j][j]%p
        for i in range(j+1,len(A)):
            w=div(A[i][j],A[j][j])
            A[i]=[(x-w*y)%p for x,y in zip(A[i],A[j])]
    return d%p
def det_exact(M):
    N=len(M)
    ds=[lcm(*(F(a).denominator for a in row)) for row in M]
    A=[[int(F(a)*d) for a in row] for row,d in zip(M,ds)]
    dp=[1]+[0]*((1<<N)-1)
    for s in range(1,1<<N):
        k=s.bit_count()
        rest=s
        j=0
        while rest:
            bit=rest & -rest
            i=bit.bit_length()-1
            dp[s]+=(-1)**(k-1-j)*A[k-1][i]*dp[s^bit]
            j+=1
            rest^=bit
    return F(dp[-1],prod(ds))
def solve_direct(nodes, rhs):
    A=[[F(x**k) for x in nodes] for k in (1,2,3)]
    b=list(rhs)
    for j in range(3):
        i=next(i for i in range(j,3) if red(A[i][j]))
        A[i],A[j],b[i],b[j]=A[j],A[i],b[j],b[i]
        m=div(1,A[j][j])
        A[j]=[m*x for x in A[j]]
        b[j]=sc(b[j],m)
        for i in range(3):
            if i==j:continue
            m=A[i][j]
            A[i]=[x-m*y for x,y in zip(A[i],A[j])]
            b[i]=add(b[i],sc(b[j],-m))
    assert A==[[int(i==j) for i in range(3)] for j in range(3)]
    return dict(zip(nodes,b))
X=(0,1)
def calc(a,b,c,z):
    ea=div(a**3,6)
    Ns=(a,b,c)
    S=a+b+c
    S2=a*b+a*c+b*c
    if direct:
        p4=mm((0,1),(-a,1),(-b,1),(-c,1))
        I=lambda t: -sum(F(k)*t**(i+1)/(i+1) for i,k in enumerate(p4))
    else:
        I=lambda t: n(div(-t**5,5)+div(S*t**4,4)-div(S2*t**3,3)+div(a*b*c*t*t,2))
    L={t:div(prod(z-r for r in Ns if r!=t),prod(t-r for r in Ns if r!=t)) for t in Ns}
    A=div(L[a]*I(a),ea)
    B=n(L[b]*I(b))
    C=n(L[c]*I(c))
    assert all(red(x) for x in (A,B,C))
    D=(B,A)
    U=sc((div(b**3,6),-1),div(1,a*(b-a)))
    db=add((div(b,2),),sc(U,div(-a,b)))
    ell=lambda t: add(sc(X,div(3*a,2)),sc(add(sc(X,b-div(a,2)),(div(b**3*(b-2*a),12),)),div(t-a,b-a)))
    H=lambda t: add(sc(X,div(a,2)),sc(add(mul(X,db),sc(U,ea),sc(X,div(-a,2))),div(t-a,b-a)))
    m0=sc(D,div(c*c,2))
    m1=add(sc(D,div(c**3,3)),sc(X,-C))
    m2=add(sc(D,div(c**4,4)),sc(ell(c),-C))
    Delta={t:prod(t-r for r in Ns if r!=t) for t in Ns}
    if direct:
        Ss=solve_direct(Ns,(m0,m1,m2))
    else:
        Ss={}
        for t in Ns:
            u,v=(r for r in Ns if r!=t)
            Ss[t]=sc(add(m2,sc(m1,-u-v),sc(m0,u*v)),div(1,t*Delta[t]))
    P=add(sc(mul(Ss[a],D),ea),mm(Ss[b],X,D),sc(mul(Ss[c],X),-C),sc(mul(H(c),D),C))
    ka=div(a*(a-z),2)
    kb=add(sc(mul(X,db),b-z),sc(U,ea*(a-z)))
    sample_c=add(sc(mul(D,Ss[a]),-ea*(a-z)),sc(mm(D,Ss[b],X),-(b-z)),sc(mul(X,Ss[c]),C*(c-z)))
    left=add(sc(mul(X,D),L[a]*C*ka),sc(mul(D,kb),L[b]*C),sc(sample_c,L[c]))
    col={t:add(ell(z),sc(X,t-S)) for t in Ns}
    f1=sc(mul(D,col[a]),div(C*ea*(a-z),a*Delta[a]))
    f2=sc(mm(D,col[b],X),div(C*(b-z),b*Delta[b]))
    f3=sc(mm(X,col[c]),div(-C*C*(c-z),c*Delta[c]))
    Q=add(left,sc(add(f1,f2,f3),-1))
    return P,Q
for p in (1237,202987):
    assert p>13 and 429%p and all(p%i for i in range(2,isqrt(p)+1))
    roots=tuple(t for t in range(p) if at(D6,t)%p==0)
    assert len(roots)==6 and 0 not in roots and 1 not in roots
    assert tuple(red(429*v) for v in mm(*[(-t,1) for t in roots]))==tuple(v%p for v in D6)
    out=[]
    for a,b,c in permutations(roots,3):
        for z in roots+(0,1):
            if z in (a,b,c):continue
            P,Q=calc(a,b,c,z)
            assert len(P)==len(Q)==4 and red(P[-1]) and red(Q[-1]),(p,a,b,c,z)
            syl=tuple((0,)*k+f+(0,)*(2-k) for f in (P,Q) for k in range(3))
            if direct:
                d=red(det_exact(syl))
            else:
                assert gcd(P,Q)==(1,), (p,a,b,c,z)
                d=det_mod(syl)
            assert d,(p,a,b,c,z)
            out.append((red(P[-1]),red(Q[-1]),d))
    assert len(out)==600
    print(p,"600 fixed placements; two cubic leading and Sylvester products",
          *(prod(v)%p for v in zip(*out)))
