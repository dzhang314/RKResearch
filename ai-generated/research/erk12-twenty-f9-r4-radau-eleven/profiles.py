"""Exact rational forward decoder, root-multiset tree spans and source paths."""
from fractions import Fraction as Q
from functools import lru_cache
from math import prod
def eye(i,n):return [Q(j==i)for j in range(n)]
def dot(a,b):return sum(x*y for x,y in zip(a,b,strict=True))
def subst(a,x):return sum(z*x**n for n,z in enumerate(a))
def I(a):return [Q(0)]+[v/(j+1)for j,v in enumerate(a)]
def elim(A):
    A=[list(row)for row in A]
    cols=len(A[0]);k=0;piv=[]
    for j in range(cols):
        hit=next((i for i in range(k,len(A))if A[i][j]),None)
        if hit is None:continue
        A[k],A[hit]=A[hit],A[k]
        z=A[k][j];A[k]=[v/z for v in A[k]]
        for i,row in enumerate(A):
            if i!=k and row[j]:A[i]=[v-row[j]*w for v,w in zip(row,A[k])]
        piv.append(j);k+=1
        if k==len(A):break
    return piv,A
def rank(A):return len(elim(A)[0])
def solve(M,B):
    P,A=elim([row+b for row,b in zip(M,B,strict=True)])
    assert P==list(range(len(M)))
    return [row[len(M):]for row in A]
def front():
    A=[list(map(Q,r.split()))for r in ('','1/3','0 2/3','1/12 1/3 -1/12','7/4 -9 9/4 6',
        '-3/64 9/8 -9/64 -27/64 -1/64','-65/4 81 9/4 -33 -1 -32')]
    b=list(map(Q,'11/120 0 27/40 27/40 1/12 -8/15 1/120'.split()))
    c=list(map(sum,A));A.append(b)
    rhs=[eye(0,8),eye(7,8),b+[Q(0)],[q*x for q,x in zip(b,c)]+[Q(0)]]
    M=lambda n:[eye(0,n),[Q(1)]*n,[Q(1,j+1)for j in range(n)],[Q(1,j+2)for j in range(n)]]
    D3=solve(M(4),rhs)
    mid=Q(1,2)
    A.append([subst(I(v),mid)for v in zip(*D3)])
    D4=solve(M(5)+[[mid**j for j in range(5)]],[row+[Q(0)]for row in rhs]+[eye(8,9)])
    D4col=list(zip(*D4))
    assert [subst(v,Q(0))for v in D4col]==eye(0,9)
    assert [subst(v,Q(1))for v in D4col]==eye(7,9)
    assert [subst(I(v),Q(1))for v in D4col]==b+[Q(0)]*2
    assert [subst(I(v),mid)for v in D4col]==A[-1]+[Q(0)]
    return A,D4,b
A,D,b=front()
@lru_cache(None)
def size(t):return 1+sum(map(size,t))
@lru_cache(None)
def fac(t):return size(t)*prod(map(fac,t))
def multisets(pool,total,start=0):
    if total==0:yield ();return
    for i in range(start,len(pool)):
        t=pool[i];q=size(t)
        if q>total:break
        for tail in multisets(pool,total-q,i):yield (t,)+tail
levels=[None,((),)]
for n in range(2,13):
    pool=[t for q in levels[1:]for t in q]
    levels.append(tuple(multisets(pool,n-1)))
@lru_cache(None)
def phi(t):
    if not t:return [Q(1)]*9
    return [prod(sum(a*v for a,v in zip(row,phi(s)))for s in t)for row in A]
def rho(t,n=8):
    m=size(t)
    d=[dot(row,phi(t))for row in D]+[Q(0)]*(n-5)
    return [Q(m,fac(t))*(m==j+1)-v for j,v in enumerate(d)]
def rdiff(a,b):return [x-y for x,y in zip(a,b,strict=True)]
def path(t):
    w='';v=[]
    while True:
        h=[c for c in t if size(c)>=6]
        if not h:return v
        assert len(h)==1
        u=h[0];w='X'*(size(t)-size(u)-1)+w
        v.append((u,w));t=u;w='L'+w
def verify():
    polynomials=[
        ('5/126','-10/21','5/3','-20/9','1'),
        ('-1/77','5/22','-40/33','30/11','-30/11','1'),
        ('7/1716','-14/143','105/143','-350/143','105/26','-42/13','1')]
    for row in polynomials:
        G=list(map(Q,row));assert G[-1]==1
        assert all(not sum(v/(k+j+2)for j,v in enumerate(G))for k in range(len(G)-1))
    assert [len(s)for s in levels[1:]]==[1,1,2,4,9,20,48,115,286,719,1842,4766]
    assert all(not any(rho(t))for ts in levels[1:6]for t in ts)
    assert all(sum(a*x for a,x in zip(b,phi(t)))==Q(1,fac(t))for ts in levels[1:7]for t in ts)
    groups=[[],[],[]];V=[Q(0),Q(1),Q(-3),Q(2),Q(0),Q(0),Q(0),Q(0)]
    U=[Q(0),Q(1),Q(-7),Q(18),Q(-20),Q(8),Q(0),Q(0)]
    guard=(Q(0),Q(1,2),Q(1))
    for n in (6,7,8):
        groups[n-6]=[rho(t)for t in levels[n]if all(size(c)<=5 for c in t)]
        assert all(not subst(f,x)for f in groups[n-6]for x in guard)
    for t in levels[6]:
        d=rdiff(rho((t,)), I(rho(t))[:8])
        assert d[7]==0 and all(not subst(d,x)for x in guard)
    for t in levels[7]:
        if len(t)==1:continue
        d=rdiff(rho((t,)), I(rho(t))[:8])
        assert all(not subst(d,x)for x in guard)
    assert rank(groups[0])==rank(groups[0]+[V,U])==2
    assert rank(groups[0]+groups[1])==4
    assert rank(sum(groups,[]))==5
    counts=[0]*4
    for ts in levels[1:12]:
        for t in ts:
            v=path(t);paired=set()
            for i,(u,w) in enumerate(v):
                if i in paired:continue
                if len(w)<=2:counts[0]+=1;continue
                m=size(u)
                if m==7 and len(u)==1:
                    assert len(w)==3 and v[i+1]==(u[0],'L'+w)
                    counts[3]+=1;paired.add(i+1);continue
                if len(w)==3:
                    assert m==6 or m==7 and len(u)>1
                    counts[1]+=1;continue
                assert m==6 and len(w)==4 and w.startswith('X')
                counts[2]+=1
    print('Exact rational genuine source ranks 2/4/5; rooted capped-order path budget',counts)
if __name__=='__main__':verify()
