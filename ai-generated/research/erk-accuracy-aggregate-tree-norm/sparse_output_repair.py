"""Exact small-row basis pursuit with rational primal and dual certificates."""
from fractions import Fraction as Q

def dot(a,b):
    return sum(x*y for x,y in zip(a,b))

def invert(cols):
    n=len(cols);a=[list(row)+[Q(i==j) for j in range(n)] for i,row in enumerate(zip(*cols))]
    for j in range(n):
        k=next((i for i in range(j,n) if a[i][j]),None)
        if k is None:raise ValueError("singular basis")
        a[j],a[k]=a[k],a[j]
        p=a[j][j];a[j]=[v/p for v in a[j]]
        for i in range(n):
            if i!=j:
                p=a[i][j];a[i]=[v-p*w for v,w in zip(a[i],a[j])]
    return [row[n:] for row in a]

def independent_indices(cols):
    span=[];indices=[]
    for i,c in enumerate(cols):
        v=list(c)
        for p,w in span:
            q=v[p];v=[a-q*b for a,b in zip(v,w)]
        p=next((j for j,a in enumerate(v) if a),None)
        if p is not None:
            span.append((p,[a/v[p] for a in v]));indices.append(i)
    return indices

def minimum_l1(M,r):
    """Full row rank, exact rational inputs; Bland primal simplex."""
    cols=[tuple(map(Q,v)) for v in zip(*M)];r=list(map(Q,r));m,n=len(r),len(cols)
    P=cols+[tuple(-x for x in c) for c in cols]
    B=independent_indices(cols)
    assert len(B)==m
    inv=invert([P[i] for i in B])
    x=[dot(v,r) for v in inv]
    B=[i+n if a<0 else i for i,a in zip(B,x)]
    for it in range(10000):
        inv=invert([P[i] for i in B]);x=[dot(v,r) for v in inv]
        assert min(x)>=0
        y=list(map(sum,zip(*inv)))
        j=next((j for j,c in enumerate(P) if dot(y,c)>1),None)
        if j is None:break
        v=[dot(row,P[j]) for row in inv]
        k=min((i for i,a in enumerate(v) if a>0),key=lambda i:(x[i]/v[i],B[i]))
        B[k]=j
    else:raise AssertionError("simplex iteration limit")
    d=[Q(0)]*n
    for i,a in zip(B,x):d[i%n]+=a if i<n else -a
    assert [dot(row,d) for row in M]==r
    assert all(abs(dot(y,c))<=1 for c in cols)
    assert sum(map(abs,d))==dot(y,r)
    assert sum(bool(x) for x in d)<=m
    return d,y,it

def grade3_repair(A,b):
    c=[sum(row) for row in A];Ac=[dot(row,c[:len(row)]) for row in A]
    M=[[Q(1)]*len(c),c,[x*x for x in c],Ac]
    target=[Q(1),Q(1,2),Q(1,3),Q(1,6)]
    r=[z-dot(row,b) for z,row in zip(target,M)]
    d,y,it=minimum_l1(M,r)
    return [a+x for a,x in zip(b,d)],d,y,it

def check_small():
    """Independent exact enumeration of all bases on small test matrices."""
    from itertools import combinations
    from random import Random
    rng=Random(20270102);count=0
    for m in range(1,5):
        for _ in range(30):
            while True:
                cols=[tuple(Q(rng.randrange(-4,5)) for j in range(m)) for i in range(m+3)]
                if len(independent_indices(cols))==m:break
            M=list(zip(*cols));r=[Q(rng.randrange(-5,6)) for j in range(m)]
            d,y,it=minimum_l1(M,r)
            costs=[]
            for B in combinations(cols,m):
                try:inv=invert(B)
                except ValueError:continue
                costs.append(sum(abs(dot(v,r)) for v in inv))
            assert sum(map(abs,d))==min(costs)
            count+=1
    print(count,"exact comparisons with exhaustive basis enumeration")

if __name__=="__main__":
    check_small()
