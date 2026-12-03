#!/usr/bin/env python3
"""Independent stdlib high-cut check at all fixed ordered proper pairs."""
from fractions import Fraction
from itertools import combinations
from math import comb,isqrt,prod
from sys import argv
assert argv[1:] in ([],["direct"])
direct=bool(argv[1:])
D=(1,-27,225,-825,1485,-1287,429)

for p in (1237,1361,202751,202987):
    assert p>17 and 429%p and all(p%j for j in range(2,isqrt(p)+1))
    inv=lambda x:pow(x%p,-1,p)
    def ev(a,x):
        y=0
        for v in reversed(a):
            y=(y*x+v)%p
        return y
    def mul(a,b):
        r=[0]*(len(a)+len(b)-1)
        for i,u in enumerate(a):
            for j,v in enumerate(b):
                r[i+j]+=u*v
        return [x%p for x in r]
    def hull(a):
        if direct:
            return [(-1)**(len(a)-j)*sum(prod(s) for s in combinations(a,len(a)-j))
                    for j in range(len(a)+1)]
        h=[1]
        for x in a:
            h=mul(h,[-x,1])
        return h
    def iat(a,x):
        if direct:
            f=sum(Fraction(v*x**(j+1),j+1) for j,v in enumerate(a))
            return f.numerator*inv(f.denominator)%p
        return sum(v*pow(x,j+1,p)*inv(j+1) for j,v in enumerate(a))%p
    def lin(a,b):
        m=[[(int(v)%p) for v in row]+[val%p] for row,val in zip(a,b)]
        n=len(m)
        for i in range(n):
            k=next(j for j in range(i,n) if m[j][i])
            m[k],m[i]=m[i],m[k]
            m[i]=[u*inv(m[i][i])%p for u in m[i]]
            for j in range(n):
                if j!=i:
                    c=m[j][i]
                    m[j]=[(u-c*v)%p for u,v in zip(m[j],m[i])]
        return [row[n] for row in m]
    def interp(ts,values):
        if direct:
            return lin([[pow(t,j,p) for j in range(len(ts))] for t in ts],values)
        g=[0]*len(ts)
        for t,v in zip(ts,values):
            rest=[z for z in ts if z!=t]
            s=v*inv(prod(t-z for z in rest))
            g=[(a+s*b)%p for a,b in zip(g,hull(rest))]
        return g
    roots=tuple(t for t in range(p) if ev(D,t)==0)
    assert len(roots)==6 and not ({0,1}&set(roots))
    assert [(429*v)%p for v in hull(roots)]==[v%p for v in D]
    N=(0,*roots,1)
    if direct:
        b=lin([[pow(t,j,p) for t in N] for j in range(8)],[inv(j+1) for j in range(8)])
        beta=dict(zip(N,b))
        a=[1]; b=[-1,2]
        for k in range(1,7):
            c=mul(b,[-1,2])
            a,b=b,[((2*k+1)*v-k*(a[j] if j<len(a) else 0))*inv(k+1)%p for j,v in enumerate(c)]
        H8=[(v+(a[j] if j<len(a) else 0))%p for j,v in enumerate(b)]
    else:
        beta={t:iat(hull(tuple(z for z in N if z!=t)),1)*inv(prod(t-z for z in N if z!=t))%p for t in N}
        H8=[sum((-1)**(n-j)*comb(n,j)*comb(n+j,j) for n in (6,7) if j<=n) for j in range(8)]
    assert all(beta.values()) and ev(H8,0)==0
    assert all(sum(beta[t]*pow(t,j,p) for t in N)%p==inv(j+1) for j in range(14))
    a6=a7=1
    count=0
    for sigma in roots:
        sites=tuple(x for x in roots if x!=sigma)
        P=hull(sites)
        XP=[0]+P
        OP=[P[0]]+[P[j]-P[j-1] for j in range(1,len(P))]+[-P[-1]]
        T={t:iat(XP,t) for t in roots}
        S={t:(iat(OP,1)-iat(OP,t))%p for t in sites}
        assert all(T.values()) and all(S.values()) and ev(P,sigma) and ev(H8,sigma)
        slope={t:(prod(t-z for z in sites if z!=t)%p if direct else
                  ev([j*P[j] for j in range(1,len(P))],t)) for t in sites}
        F=interp(sites,[-beta[t]*slope[t]*T[t]*S[t]%p for t in sites])
        assert len(F)==5 and F[4] and all(ev(F,t) for t in sites)
        for theta in sites:
            ss=tuple(t for t in sites if t!=theta)
            v=[ev(H8,t)*inv(T[t])%p for t in ss]
            g=interp(ss,v)
            g0=g[3]
            g1=interp(ss,[t*z%p for t,z in zip(ss,v)])[3]
            q6=sum(c*pow(g1,j,p)*pow(g0,4-j,p) for j,c in enumerate(F))%p
            q7=g[2] or g[3]
            assert q6 and q7
            a6=a6*q6%p; a7=a7*q7%p
            count+=1
    assert count==30
    print(f"{p}: {count} ordered proper pairs; homogeneous-six and affine-seven products {a6}, {a7}")
