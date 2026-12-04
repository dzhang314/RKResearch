"""Certified affine high-mode compensation vetoes for two folds of the exact real ERK12 witness."""

from pathlib import Path
from hashlib import sha256
from os import environ
from runpy import run_path
from itertools import product
from functools import cache
from math import prod
from fractions import Fraction as Fr
import sys
from flint import arb,arb_mat,fmpq as Q,fmpq_mat as QM,ctx
R=Path(environ.get('RK_RESEARCH_DIR','/tmp/rk-moving/ai-generated/research'))
S=R/'erk12-f9-offmesh-interleaved-repeat-twelve'
assert sha256((S/'MANIFEST.sha256').read_bytes()).hexdigest()=='dbf63353acd9a9101f0c666e6408ea8ab0495a163ff77ebfbd8e8bd7a51d8fb6'
for line in (S/'MANIFEST.sha256').read_text().splitlines():
    h,f=line.split('  ');assert sha256((S/f).read_bytes()).hexdigest()==h,f
sys.path.insert(0,str(S))
from literal import actual
from physical import physical,FWD
from trees import part_levels,name,size,den
A,b=physical(actual(verbose=False),check=False)
A,b=[[x.v for x in row]for row in A],[x.v for x in b]
ca=[sum(row,arb(0))for row in A]
@cache
def T(n):
    return tuple(t for L in part_levels(n)for t in L)
def pad(a,m,z=arb(0)):return list(a)+[z]*(m-len(a))
def unscaled(A,zero,one):
    @cache
    def F(t):return [prod((Z[j]for Z in (U(ch)for ch in t)),start=one)for j in range(len(A))]
    @cache
    def U(t):return [sum((a*b for a,b in zip(row,F(t))),zero) for row in A]
    return F,U
front=run_path(str(FWD))
A9=front['front']()[0]
A9=[[Q(x.numerator,x.denominator)/2 for x in row]for row in A9]
c9=[sum(row,Q(0))for row in A9]
F9,_=unscaled(A9,Q(0),Q(1))
def select(a,rank):
    J=[];G=[]
    for i,u in enumerate(a):
        if rank(G+[u])>len(J):J.append(i);G.append(u)
    return J,G
D={}
for n in (5,6):
    td=T(n)
    V=[[x*Q(den(t),size(t))-c**(size(t)-1)for x,c in zip(F9(t),c9,strict=True)]for t in td]
    I,G=select(V,lambda v:QM(v).rank())
    D[n]=G
    print('exact forward defect',n,'rank',len(G),'pivot trees',[name(td[i])for i in I])
def fold(i,j):
    assert i<j<len(A)
    W=[];w=b[:]
    w[i]+=w[j];w.pop(j)
    for k,row in enumerate(A):
        if k==j:continue
        rr=row[:]
        if k>j:rr[i]+=rr[j];rr.pop(j)
        W.append(rr)
    assert all(len(row)==k for k,row in enumerate(W))
    return W,w
def constraints(K,n,co):
    if K>=9:
        return [[c**i for c in co[:K]]for i in range(n)]+[[arb(x)for x in row]+[arb(0)]*(K-9)for row in D[n]]
    _,V=select([F9(t)[:K]for t in T(n)],lambda v:QM(v).rank())
    return [[arb(x)for x in row]for row in V]
def kernel(AA):
    n=len(AA[0]);r=len(AA)
    # Deterministic interval column pivoting.
    M=[list(a)for a in AA];J=list(range(n));p=[]
    for k in range(r):
        if k>=n:return []
        i,j=max(product(range(k,r),range(k,n)),key=lambda ij:float(M[ij[0]][ij[1]].abs_lower()))
        if 0 in M[i][j]:
            # The pure moment/forward defect rows above are an exact spanning set,
            # but not necessarily independent for a small K.
            raise ValueError('unearned constraint rank',k,r)
        M[k],M[i]=M[i],M[k];J[k],J[j]=J[j],J[k]
        for u in M:u[k],u[j]=u[j],u[k]
        m=M[k][k]
        M[k]=[x/m for x in M[k]];M[k][k]=arb(1)
        for i in range(r):
            if i==k:continue
            x=M[i][k];M[i]=[u-x*v for u,v in zip(M[i],M[k],strict=True)];M[i][k]=arb(0)
    ret=[]
    for j in range(r,n):
        z=[arb(0)]*n
        z[J[j]]=arb(1)
        for i in range(r):z[J[i]]=-M[i][j]
        ret.append(z)
    return ret

def dot(a,b):
    return sum((u*v for u,v in zip(a,b,strict=True)),arb(0))
def normN(t):
    return arb(Q(den(t),size(t)))
def Cmat(K):
    r=len(K);n=len(K[0]);V=[list(row)for row in K];I=list(range(r));J=list(range(n));m=[]
    for k in range(min(r,n)):
        i,j=max(product(range(k,r),range(k,n)),key=lambda ij:float(V[ij[0]][ij[1]].abs_lower()))
        if 0 in V[i][j]:break
        I[k],I[i]=I[i],I[k];V[k],V[i]=V[i],V[k]
        J[k],J[j]=J[j],J[k]
        for q in V:q[k],q[j]=q[j],q[k]
        a=V[k][k]
        m.append(a)
        V[k]=[x/a for x in V[k]]
        for i in range(k+1,r):
            x=V[i][k];V[i]=[a-x*b for a,b in zip(V[i],V[k],strict=True)]
            V[i][k]=arb(0)
    return I[:len(m)],J[:len(m)],m

def affine(K,W,w,N=12):
    Z,O=arb(0),arb(1); n=len(W)
    c=[sum(row,Z)for row in W]; k5=kernel(constraints(K,5,c));k6=kernel(constraints(K,6,c))
    d=len(k5);m=(n-K)*d
    P0=arb_mat([pad(row,n,Z)for row in W]);b0=arb_mat(1,n,w)
    K5=arb_mat(k5)if d else None;K6=arb_mat(k6)if k6 else None
    zero=arb_mat(n,m)
    @cache
    def engine(t):
        n0=size(t);v0=[O]*n;v1=zero
        for u in t:
            o,r=uv(u)
            nv=[v*o[i,0]for i,v in enumerate(v0)]
            if n0>=7 and m:
                v1=arb_mat([[v0[i]*r[i,j]+v1[i,j]*o[i,0]for j in range(m)]for i in range(n)])
            v0=nv
        return arb_mat(n,1,v0),v1
    @cache
    def uv(t):
        a,b=engine(t);a0=P0*a
        if size(t)<6 or not m:return a0,zero
        w0=K5*arb_mat(K,1,[a[i,0]for i in range(K)])
        D=P0*b
        for i in range(K,n):
            for j in range(d):D[i,(i-K)*d+j]+=w0[j,0]
        return a0,D
    M=[]
    for t in T(N):
        if size(t)<=6:continue
        p0,p1=engine(t)
        q0=(b0*p0)[0,0]
        q1=list((b0*p1).entries())if m else []
        if K6 is not None:q1+=list((K6*arb_mat(K,1,[p0[i,0]for i in range(K)])).entries())
        q2=arb(Q(1,size(t)))-q0*normN(t)
        M.append([v*normN(t)for v in q1]+[q2])
    return M,m+len(k6)

for j,i in ((19,12),(16,15)):
    W,w=fold(i,j)
    for K in range(9,20):
        # A prescribed finite order cohort suffices; retain no near-zero rank assumptions.
        N = 12 if (i == 12 and K in (15,17,18,19)) or (i == 15 and K in (15,16)) else 10
        L,c=affine(K,W,w,N)
        I,J,p=Cmat(L)
        assert len(p)==c+1
        val=arb_mat([[L[h][l]for l in J]for h in I]).det()
        assert 0 not in val
        print('closed physical pair',i+1,j+1,'cut',K,'grade',N,
              'parameters',c,'augmented minor',val.str(11),flush=True)
