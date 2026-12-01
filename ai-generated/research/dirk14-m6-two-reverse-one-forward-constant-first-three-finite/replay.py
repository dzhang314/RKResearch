#!/usr/bin/env python3
"""First-clean quadratic-field norms and nonzero first-triple resultant specialization."""
from math import comb, isqrt, prod

D=(1,-27,225,-825,1485,-1287,429)
L=tuple((-1)**(7-j)*comb(7,j)*comb(7+j,j) for j in range(8))
assert tuple((i+1)*L[i+1] for i in range(7))==tuple(56*d for d in D)

def val(f,a,p):
    v=0
    for c in reversed(f):
        v=(v*a+c)%p
    return v

def divide(f,a,p):
    q=[0]*(len(f)-1)
    q[-1]=f[-1]%p
    for i in range(len(q)-2,-1,-1):
        q[i]=(f[i+1]+a*q[i+1])%p
    assert (f[0]+a*q[0])%p==0
    return tuple(q)

def trim(f):
    while f and not f[-1]:
        f.pop()
    return f

def remainder(f,g,p):
    f=trim(list(f))
    while len(f)>=len(g):
        k=len(f)-len(g)
        m=f[-1]*pow(g[-1],-1,p)%p
        for j,r in enumerate(g):
            f[j+k]=(f[j+k]-m*r)%p
        trim(f)
    return f

def gcd(f,g,p):
    while g:
        f,g=g,remainder(f,g,p)
    return trim(list(f))

def sylvester(f,g,p):
    # Independent determinant, not the polynomial remainder loop above.
    m,n=len(f)-1,len(g)-1
    rows=[[0]*(m+n) for _ in range(m+n)]
    for i in range(n):
        rows[i][i:i+m+1]=f[::-1]
    for i in range(m):
        rows[n+i][i:i+n+1]=g[::-1]
    v=1
    for j in range(m+n):
        i=next((i for i in range(j,m+n) if rows[i][j]%p),None)
        if i is None:
            return 0
        if i!=j:
            rows[i],rows[j]=rows[j],rows[i]
            v=-v
        pivot=rows[j][j]%p
        v=v*pivot%p
        ip=pow(pivot,-1,p)
        for i in range(j+1,m+n):
            s=rows[i][j]*ip%p
            for k in range(j,m+n):
                rows[i][k]=(rows[i][k]-s*rows[j][k])%p
    return v%p

def clean_norm(P,a,p):
    # Direct quadratic algebra; coordinates represent U+V*sqrt(6).
    def add(X,Y):
        return ((X[0]+Y[0])%p,(X[1]+Y[1])%p)
    def sc(c,X):
        return (c*X[0]%p,c*X[1]%p)
    def mul(X,Y):
        return ((X[0]*Y[0]+6*X[1]*Y[1])%p,(X[0]*Y[1]+X[1]*Y[0])%p)
    def power(X,k):
        ans=(1,0)
        for _ in range(k):
            ans=mul(ans,X)
        return ans
    def at(X):
        ans=(0,0)
        for c in reversed(P):
            ans=add(mul(ans,X),(c,0))
        return ans
    h=a*pow(10,-1,p)%p
    u=sc(h,(6,1)); v=sc(h,(6,-1))
    left=mul(mul(power(u,3),add(sc(2,v),sc(-1,u))),at(v))
    right=mul(mul(power(v,3),add(sc(2,u),sc(-1,v))),at(u))
    z=add(left,sc(-1,right))
    norm=(z[0]**2-6*z[1]**2)%p
    assert mul(z,(z[0],-z[1]))==(norm,0)
    return norm

for p in (1237,1361,202751,202987):
    assert all(p%d for d in range(2,isqrt(p)+1))
    assert (429*10*1242*7560)%p
    roots=[a for a in range(p) if val(D,a,p)==0]
    assert len(roots)==6 and 0 not in roots and 1 not in roots
    norms,res=[],[]
    for a in roots:
        P=divide(D,a,p)
        f=tuple((5*pow(3,j,p)+27)*c%p for j,c in enumerate(P))
        g=tuple((pow(6,j,p)-216)*c%p for j,c in enumerate(P))
        assert f[-1] and g[-1] and len(gcd(f,g,p))==1
        n=clean_norm(P,a,p); d=sylvester(f,g,p)
        assert n and d
        norms.append(n);res.append(d)
    print(f"{p}: six clean-quadratic norms {prod(norms)%p}; "
          f"six degree-five-pair Sylvester determinants {prod(res)%p}; Euclid agrees")
