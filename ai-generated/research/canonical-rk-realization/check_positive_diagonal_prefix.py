from fractions import Fraction as F
from itertools import permutations, product
from math import prod
from random import Random

def tree_types(p,col):
    T=[()]; order={-1:1,0:1}
    def gen(n,lo):
        if not n:yield ();return
        for u in range(lo,len(T)):
            if order[u]>n:break
            for children in gen(n-order[u],u):
                yield (u,)+children
    for n in range(2,p+1):
        new=list(gen(n-1,-int(col)))
        for v in new:order[len(T)]=n; T.append(v)
    return T,order


def cfg(p,a,b):
    w=[b[i]*a[i]**(p-2) for i in range(len(a))]
    D=sum(x*y for x,y in zip(w,a))
    def cost(order):
        c=prev=0
        for i in order:
            c+=w[i]*prev
            prev=max(prev,a[i])
        return c
    M=max(cost(o) for o in permutations(range(len(a))))
    path=[()]; losses=[0]
    mx=max(a); x=[0]+a
    for i,wi in enumerate(w,1):
        loss,j=min((losses[j]+wi*(mx-x[j]),j) for j in range(i))
        path.append(path[j]+(i-1,)); losses.append(loss)
    order=path[-1]+tuple(j for j in range(len(a)) if j not in path[-1])
    assert cost(order)==M==mx*sum(w)-losses[-1]
    return H(p),D,M,order

def H(p): return p-2

def build(p,a,b,checked):
    L,D,M,order=cfg(p,a,b)
    A=[{}]; B=[0]; orig=0
    hit=D<=M and checked
    if hit:
        rate=F(D,M); historical=origin=0
    else:
        top=max(a); benchmark=1
        A.append({0:top}); B.append(0)
    prev=0
    base={}
    for i in order:
        x=a[i]
        if hit:
            tap=rate*x if prev else 0
            vals={0:x-tap}
            if tap:vals[historical]=tap
        else:
            tap=x*x/top
            vals={0:x-tap,benchmark:tap}
        if hit and x>prev:prev=x;historical=len(A)
        base[i]=len(A); A.append(vals); B.append(0)
    for i in order:
        j=base[i]
        for k in range(L-1):
            A.append({j:a[i]}); B.append(0)
            j=len(A)-1
        B[j]=b[i]
    assert all(x>=0 and k<i for i,v in enumerate(A) for k,x in v.items())
    assert all(x>=0 for x in B)
    assert len(A)==1+len(a)*L+int(not hit)
    return A,B

def check(p,a,b,limit_profile=True,show=False):
    A,B=build(p,a,b,limit_profile)
    n=len(A)
    c=[sum(row.values()) for row in A]
    for i in range(n):
        if B[i]:assert c[i] in a
    coeff=[sum(bi*ai**j for ai,bi in zip(a,b)) for j in range(p)]
    T,order=tree_types(p,False)
    U=[]
    for t,u in enumerate(T):
        f=[prod(U[j][i] for j in u) for i in range(n)]
        assert sum(B[i]*f[i] for i in range(n))==coeff[order[t]-1],(p,t)
        U.append([sum(x*f[k] for k,x in row.items()) for row in A])
    # independent word-only tests
    def words(g):
        if not g:yield ()
        else:
            for j in range(1,g+1):
                for tail in words(g-j):yield (j,)+tail
    ct=0
    for l in range(1,p+1):
        for w in words(l):
            bvec=[F(1)]*n
            for k,j in enumerate(w[::-1]):
                if k:bvec=[sum(x*bvec[k] for k,x in row.items()) for row in A]
                bvec=[v*c[i]**(j-1) for i,v in enumerate(bvec)]
            assert sum(B[i]*bvec[i] for i in range(n))==coeff[l-1]
            ct+=1
    if show:
        _,D,M,_=cfg(p,a,b)
        print(p,a,b,'D',D,'maximum',M,'width',n,'trees',len(T),'word checks',ct)
    return len(T),ct,len(A)

if __name__=='__main__':
    for p,a,b in [(4,[F(1)],[F(1)]),(5,[F(1),F(2)],[F(1),F(1,32)]),(5,[F(1),F(2)],[F(1),F(1)]),
                  (7,[F(1,10),F(1,5),F(3,10)],[F(1),F(1,60),F(1,3000)]),(7,[F(1,10),F(1,5),F(3,10)],[F(1),F(1),F(1)]),
                  (9,[F(1,8),F(1,4),F(3,8),F(1,2)],[F(1),F(1),F(1),F(1)])]:
        check(p,a,b,show=True)
    rng=Random(1799)
    lo=hi=trees=words=0
    for m in range(1,4):
        for trial in range(12):
            p=max(2*m+1,4)+trial%2
            a=sorted(F(x,11) for x in rng.sample(range(1,12),m))
            b=[F(rng.randrange(1,2**10),2**rng.randrange(1,20)) for i in range(m)]
            for flag in (True,False):
                nt,nw,width=check(p,a,b,flag)
                lo+=width==1+m*H(p); hi+=width==2+m*H(p); trees+=nt; words+=nw
    print('Exact randomized rational fixtures:',lo,'lower',hi,'upper;',trees,'tree checks,',words,'word checks.')

if __name__=='__main__':
    p=4
    raw_a=[F(1),F(2)]; raw_b=[F(1),F(1)]
    a=[F(3,2),F(3)]; b=[F(16,9),F(1,9)]
    source=[sum(y*x**j for x,y in zip(raw_a,raw_b)) for j in range(4)]
    assert cfg(p,raw_a,raw_b)[2]==4
    assert cfg(p,a,b)[2]==12
    A,B=build(p,a,b,True)
    B[0]=source[0]-sum(B)
    assert B[0]==F(1,9)
    assert len(A)==5
    T,order=tree_types(p,False); U=[]
    for t,v in enumerate(T):
        f=[prod(U[j][i] for j in v) for i in range(5)]
        assert sum(B[i]*f[i] for i in range(5))==source[order[t]-1]
        U.append([sum(x*f[k] for k,x in row.items()) for row in A])
    print('Boundary p=2m=4: source max 4, alternate max 12, D=9,')
    print('five-stage matrix',A,'weights',B,'matches all',len(T),'raw conditions.')
