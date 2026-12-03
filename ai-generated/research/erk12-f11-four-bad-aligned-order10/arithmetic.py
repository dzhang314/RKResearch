"""Small outward interval routines; exact shadow built by guarded algebra."""
from fractions import Fraction
from flint import arb,fmpq,ctx
from math import prod
ctx.prec=1300
Z,O=arb(0),arb(1)

def ar(s):
    r=Fraction(str(s))
    return arb(fmpq(r.numerator,r.denominator))

def pval(p,x):
    o=Z
    for a in reversed(p):o=o*x+a
    return o

def pad(p,n):
    return p+[Z]*(n-len(p))

def mul(a,b):
    p=[Z]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):p[i+j]+=x*y
    return p

def fprod(xs):
    a=[O]
    for x in xs:a=mul(a,[-x,O])
    return a

def split(f,x):
    q=[Z]*(len(f)-1)
    q[-1]=f[-1]
    for j in range(len(q)-2,-1,-1):q[j]=f[j+1]+x*q[j+1]
    return q,f[0]+x*q[0]

def I(p,x=1):
    return sum((v*x**(i+1)/(i+1)for i,v in enumerate(p)),Z)

def dot(a,b):
    return sum((x*y for x,y in zip(a,b,strict=True)),Z)

def det(a,b):
    return a[0]*b[1]-a[1]*b[0]

def zero(x):
    assert 0 in x and x.rad()<ar("1e-95"),x

def esign(x):
    assert 0 not in x,x
    return 1 if x>0 else -1

def Nprime(x,L,i):
    return prod((x-y for j,y in enumerate(L)if i!=j),start=O)

def bez(Q,N,K):
    h=[Z]*(len(N)-1)
    mom=[sum((a/(i+j+1)for j,a in enumerate(K)),Z)
         for i in range(max(len(Q),len(N)))]
    for i,a in enumerate(Q):
        for j,b in enumerate(N):
            for u in range(abs(i-j)):
                h[min(i,j)+u]+=(a*b if j>i else -a*b)*mom[max(i,j)-u-1]
    return h


def solve(M,Y):
    K=[list(r)+[y]for r,y in zip(M,Y,strict=True)]
    n=len(K[0])-1
    p=[]; mins=ar("1e100")
    for j in range(n):
        k=len(p)
        I=[i for i in range(k,len(K))if 0 not in K[i][j]]
        if not I:continue
        i=max(I,key=lambda i:abs(float(K[i][j].mid())))
        K[k],K[i]=K[i],K[k]
        z=K[k][j]
        if abs(z).lower()<mins:mins=abs(z).lower()
        K[k]=[v/z for v in K[k]]
        for i in range(k+1,len(K)):
            a=K[i][j]; K[i]=[v-a*w for v,w in zip(K[i],K[k],strict=True)]
        p.append(j)
    for r in K[len(p):]:zero(r[-1])
    v=[Z]*n
    for r,j in reversed(list(zip(K,p))):v[j]=r[-1]-dot(r[:n],v)
    for a,b in zip(M,Y,strict=True):zero(dot(a,v)-b)
    return v,p,mins

def rank_lower(rows):
    Q=[list(r)for r in rows]
    k=0
    for j in range(len(Q[0])):
        inds=[i for i in range(k,len(Q))if 0 not in Q[i][j]]
        if not inds:continue
        i=max(inds,key=lambda i:abs(float(Q[i][j].mid())))
        Q[k],Q[i]=Q[i],Q[k]
        z=Q[k][j]
        Q[k]=[v/z for v in Q[k]]
        for i in range(k+1,len(Q)):
            f=Q[i][j]
            Q[i]=[u-f*v for u,v in zip(Q[i],Q[k],strict=True)]
        k+=1
        if k==len(Q):break
    return k
