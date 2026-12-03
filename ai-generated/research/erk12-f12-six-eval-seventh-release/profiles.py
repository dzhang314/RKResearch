"""Independent leaf-graft and root-multiset literal audits over Q."""
from functools import lru_cache
from math import prod
from fractions import Fraction as F
from head import build,Z,ONE,dot,pval,pad

def graft(n):
    def attach(t):
        yield tuple(sorted(t+((),)))
        for k,u in enumerate(t):
            for v in attach(u):
                yield tuple(sorted(t[:k]+(v,)+t[k+1:]))
    ts=[[],[()]]
    for k in range(2,n+1):
        ts.append(sorted({v for t in ts[-1] for v in attach(t)}))
    return ts

def multisets(n):
    bank=[(1,())]
    ts=[[],[()]]
    def write(k,lo):
        if k==0:
            yield ()
        else:
            for j in range(lo,len(bank)):
                i,t=bank[j]
                if i>k:break
                for v in write(k-i,j):yield (t,)+v
    for k in range(2,n+1):
        ts.append(list(write(k-1,0)))
        bank.extend((k,t) for t in ts[-1])
    return ts

def profile_stage(A):
    @lru_cache(None)
    def phi(t,i):
        return prod((sum(a*phi(u,j) for j,a in enumerate(A[i])) for u in t),start=ONE)
    return lambda t:[phi(t,i) for i in range(len(A))]

def profile_vec(A):
    @lru_cache(None)
    def phi(t):
        c=[phi(u) for u in t]
        return [prod((dot(r,v) for v in c),start=ONE) for r in A]
    return phi

@lru_cache(None)
def size(t):
    return 1+sum(size(u) for u in t)
@lru_cache(None)
def density(t):
    return size(t)*prod(density(u) for u in t)

def rank(rows):
    P={}
    for r in rows:
        a=list(r)
        for j in range(len(a)):
            if not a[j]:continue
            if j not in P:
                v=a[j]
                P[j]=[u/v for u in a]
                break
            v=a[j]
            a=[u-v*w for u,w in zip(a,P[j],strict=True)]
    return len(P)

def audit(label,trees,read):
    A,D11,D12,old,mu,Q,p=build()
    phi=read(A)
    V=[]
    H11=[]
    H12=[]
    high=[]
    contrast6=[]
    for n in range(1,9):
        nc=0
        for t in trees[n]:
            if n==8 and any(size(u)>5 for u in t):continue
            v=phi(t)
            g=F(n,density(t))
            pr12=[dot(row,v) for row in D12]
            q=[dot(row,v)for row in Q]
            if n<=7:V.append(v)
            if n<=6:
                assert pr12==[g if j+1==n else 0 for j in range(7)]
                assert q[2]==0
                if n<=5:assert q==[Z]*3
                if n==6:contrast6.append(q[:2])
            if n<=7:
                # This checks the original sixth truthful evaluation even
                # when one child has size six.
                assert v[11]==g*old[5]**(n-1)
            if n==7 and any(size(u)==6 for u in t):
                u=t[0]
                assert len(t)==1
                q6=[dot(row,phi(u)) for row in Q]
                assert q6[2]==0
                for i,s,m in zip((7,8,9,10),old[1:-1],mu,strict=True):
                    assert g*s**6-v[i]==dot(m,q6)
            if n in (7,8) and all(size(u)<=5 for u in t):
                nc+=1
                h12=[-v for v in pad(pr12,8)]
                h12[n-1]+=g
                assert all(pval(h12,s)==0 for s in old)
                if n==7:
                    pr11=[dot(row,v) for row in D11]
                    h11=[-v for v in pad(pr11,8)]
                    h11[n-1]+=g
                    assert q[2]==pval(h11,old[-1])
                    assert [u-w for u,w in zip(h11,h12,strict=True)]==[q[2]*a for a in pad(p,8)]
                    H11.append(h11)
                    H12.append(h12+[q[2]])
                else:high.append(h12)
        if n==7:assert nc==28
        if n==8:assert nc==47
    assert [len(trees[i]) for i in range(1,8)]==[1,1,2,4,9,20,48]
    assert [rank(V[:i]) for i in (17,37,85)]==[8,11,12]
    assert rank(contrast6)==2
    assert rank(H11)==2 and rank([r[:-1] for r in H12])==1 and rank(H12)==2
    assert rank(high+[r[:-1] for r in H12])==2
    print(label,"37 dense-six reads; 85 actual through-seven profiles; physical ranks 8/11/12")
    print(label,"20 size-six two-mode reads; 20 actual size-seven unary mismatches; q12 onset exactly seven")
    print(label,"28/47 literal safe tests, old grade-seven rank 2, new ranks 1/2, joint q12 rank 2 at seven")

if __name__=="__main__":
    audit("graft",graft(8),profile_stage)
    audit("multisets",multisets(8),profile_vec)
