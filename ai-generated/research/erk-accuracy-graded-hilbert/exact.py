"""Exact rational grade-six Gram certificates.

No numerical optimizer is trusted. The only input from the numerical
search is a rational 4x4 covariance witness.
"""
from fractions import Fraction as F
from collections import defaultdict
from itertools import permutations
from math import factorial,isqrt

def add(a,b):return tuple(x+y for x,y in zip(a,b))
def mul(a,b):
    assert not(any(a[1:]) and any(b[1:])), 'non-affine tensor Gram product'
    return (a[0]*b[0],)+tuple(a[0]*v+b[0]*u for u,v in zip(a[1:],b[1:]))
def smul(a,s):return tuple(x*s for x in a)
def const(x):return (F(x),)+(F(0),)*6
def vdot(a,x):return a[0]+sum(u*v for u,v in zip(a[1:],x))

def grade6_affines(T,e):
    idx={t:(r,i) for r,ts in T.items() for i,t in enumerate(ts)}
    group={}
    for r in (4,5,6):
        g=defaultdict(list)
        for i,t in enumerate(T[r]):g[len(t)].append(i)
        group[r]=g
    unary=group[4][1]
    assert [T[4][i][0] for i in unary]==T[3]
    d=[F(1)]*4;d[group[4][2][0]]=F(1,2)
    pairs=[(i,j)for i in range(4)for j in range(i)]
    G4=[[const(0) for j in range(4)]for i in range(4)]
    for i in range(4):G4[i][i]=const(d[i])
    for k,(i,j) in enumerate(pairs):
        a=list(const(0));a[k+1]=F(1);G4[i][j]=G4[j][i]=tuple(a)
    G={1:[[const(1)]],2:[[const(1)]],3:[[G4[i][j]for j in unary]for i in unary],4:G4}
    def kernel(t,u):
        k=len(t);a=tuple(idx[v]for v in t);b=tuple(idx[v]for v in u)
        out=const(0)
        for q in permutations(b):
            if any(i!=j for (i,_),(j,_)in zip(a,q)):continue
            z=const(1)
            for (r,i),(_,j) in zip(a,q):z=mul(z,G[r][i][j])
            out=add(out,z)
        return smul(out,F(1,factorial(k)))
    out=[]
    for r,z in [(5,{t:e[(t,)] for t in T[5]}),(6,e)]:
        for k,ids in group[r].items():
            if r==6 and k==1:continue
            a=const(0)
            for i in ids:
                t=T[r][i]
                for j in ids:
                    u=T[r][j]
                    a=add(a,smul(kernel(t,u),z[t]*z[u]))
            if any(a):out.append(a)
    return d,pairs,out

def det(M):
    if not M:return F(1)
    return sum((-1)**i*v*det([r[:i]+r[i+1:] for r in M[1:]])for i,v in enumerate(M[0]))
def pd(M):return all(det([r[:i]for r in M[:i]])>0 for i in range(1,len(M)+1))
def ldl_check(M):
    """Independent rank-one decomposition with strictly positive rational weights."""
    n=len(M);L=[[F(i==j) for j in range(n)]for i in range(n)];d=[]
    for k in range(n):
        w=M[k][k]-sum(d[j]*L[k][j]**2 for j in range(k))
        assert w>0;d.append(w)
        for i in range(k+1,n):
            L[i][k]=(M[i][k]-sum(d[j]*L[i][j]*L[k][j]for j in range(k)))/w
    assert all(M[i][j]==sum(d[k]*L[i][k]*L[j][k]for k in range(n))
               for i in range(n) for j in range(n))
    return True
def floor_sqrt(x,N=10**30):
    assert x>=0
    return F(isqrt(x.numerator*N*N//x.denominator),N)
def matrices(diag,pairs,x):
    G=[[F(0)for j in diag]for i in diag]
    for i,v in enumerate(diag):G[i][i]=v
    for (i,j),v in zip(pairs,x):G[i][j]=G[j][i]=v
    return G

def certificate(T,e,x):
    diag,pairs,aff=grade6_affines(T,e)
    G=matrices(diag,pairs,x);assert pd(G) and ldl_check(G)
    L=F(0);u=const(0)
    for a in aff:
        r=floor_sqrt(vdot(a,x));assert r>0
        L+=r
        u=add(u,add(smul(a,1/(2*r)),const(r/2)))
    # AM-GM tangent is an affine upper bound for the whole objective.
    Q=matrices([F(0)]*4,pairs,[v/2 for v in u[1:]])
    D=[sum(Q[i][j]*G[j][i]for j in range(4))/diag[i]for i in range(4)]
    eps=F(1,10**20)
    while not pd([[(D[i]+eps if i==j else 0)-Q[i][j] for j in range(4)] for i in range(4)]):eps*=10
    assert ldl_check([[(D[i]+eps if i==j else 0)-Q[i][j] for j in range(4)] for i in range(4)])
    U=u[0]+sum((v+eps)*a for v,a in zip(D,diag))
    assert L<=U and U-L<2*L/10**8, (float(L),float(U),float(U/L-1))
    return L,U,eps
