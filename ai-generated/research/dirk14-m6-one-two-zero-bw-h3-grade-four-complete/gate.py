#!/usr/bin/env python3
"""The fixed late-count guards in two stdlib implementations."""
from fractions import Fraction as Q
from itertools import combinations, permutations
from math import comb,isqrt,prod
from sys import argv

assert argv[1:] in ([],['direct'])
direct=argv[1:]==['direct']
D=(1,-27,225,-825,1485,-1287,429)
H=tuple(sum((-1)**(n-k)*comb(n,k)*comb(n+k,k) for n in (6,7) if k<=n)
        for k in range(8))
def ev(a,x):
    v=0
    for c in reversed(a):
        v=v*x+c
    return v
def hull(rs):
    if direct:
        n=len(rs)
        return tuple((-1)**(n-k)*sum(prod(u) for u in combinations(rs,n-k))
                     for k in range(n+1))
    f=(1,)
    for z in rs:
        f=tuple(((f[k-1] if k else 0)-(z*f[k] if k<len(f) else 0))%p
                for k in range(len(f)+1))
    return f
def prim(a,x):
    if direct:
        return sum(Q(c*x**(j+1),j+1) for j,c in enumerate(a))
    return sum(c*pow(x,j+1,p)*pow(j+1,-1,p) for j,c in enumerate(a))%p
def mod(a):
    a=Q(a)
    assert a.denominator%p
    return a.numerator*pow(a.denominator,-1,p)%p
def lag(rs,t):
    a=hull(tuple(x for x in rs if x!=t))
    den=ev(a,t)
    assert den%p
    if direct:
        return tuple(Q(x,den) for x in a)
    return tuple(x*pow(den%p,-1,p)%p for x in a)
def interp(rs,ys):
    n=len(rs)
    if not direct:
        ls=tuple(lag(rs,t) for t in rs)
        return tuple(sum(y*l[k] for y,l in zip(ys,ls))%p for k in range(n))
    m=[[Q(x**k) for k in range(n)]+[Q(y)] for x,y in zip(rs,ys)]
    for k in range(n):
        j=next(i for i in range(k,n) if m[i][k])
        m[k],m[j]=m[j],m[k]
        w=m[k][k]; m[k]=[v/w for v in m[k]]
        for i in range(n):
            if i==k: continue
            w=m[i][k]
            m[i]=[x-w*y for x,y in zip(m[i],m[k])]
    return tuple(r[-1] for r in m)
for p in (1237,1361,202751,202987):
    assert p>13 and 429%p and all(p%i for i in range(2,isqrt(p)+1))
    if direct:
        root=tuple(x for x in range(p) if sum(q*pow(x,k,p) for k,q in enumerate(D))%p==0)
    else:
        root=tuple(x for x in range(p) if ev(D,x)%p==0)
    assert len(root)==6 and 0 not in root and 1 not in root
    assert tuple((429*c)%p for c in hull(root))==tuple(c%p for c in D)
    fixed=(0,1)+root
    beta={t:prim(lag(fixed,t),1) for t in fixed}
    assert all(mod(b) for b in beta.values())
    out=[]
    for a,theta in permutations(root,2):
        r=tuple(x for x in root if x!=a)
        W=tuple(x for x in r if x!=theta)
        P=hull(r)
        TP=(0,)+P
        RP=P+(0,)
        S=tuple(c-d for c,d in zip(RP,TP))
        T={x:prim(TP,x) for x in (a,)+r}
        Sr={x:prim(S,1)-prim(S,x) for x in r}
        assert all(mod(value) for value in T.values()) and ev(P,a)%p
        f=interp(r,tuple(-beta[x]*prod(x-y for y in r if y!=x)*T[x]*Sr[x] for x in r))
        assert mod(f[4]) and all(mod(ev(f,x)) for x in r)
        vals=tuple(Q(ev(H,x),T[x]) if direct else ev(H,x)*pow(mod(T[x]),-1,p)%p for x in W)
        g=interp(W,vals)
        k=interp(W,tuple(x*y for x,y in zip(W,vals)))
        assert mod(g[2]) or mod(g[3])
        h=sum(u*mod(k[3])**i*mod(g[3])**(4-i) for i,u in enumerate(map(mod,f)))%p
        assert h
        out.append((h,mod(g[2]) or mod(g[3])))
    assert len(out)==30
    print(p,len(out),"homogeneous and affine guards",*(prod(c)%p for c in zip(*out)))
