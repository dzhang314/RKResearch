"""Exact tree-residual L2 squared via multiset logarithmic derivatives.
Rational coefficients; only enumerate trees through floor((N-1)/2).
"""
from collections import Counter
from fractions import Fraction as Q
from math import factorial,prod,comb,lcm
from pathlib import Path
from functools import lru_cache
import numpy as np

def level_sequences(n):
    # Beyer-Hedetniemi tall-first traversal, one mutable length-n array.
    a=list(range(n))
    while True:
        yield a
        p=n-1
        while p>0 and a[p]==1:p-=1
        if p==0:return
        q=p-1
        while a[q]!=a[p]-1:q-=1
        for i in range(p,n):a[i]=a[i-(p-q)]

def shape(a):
    def visit(i):
        start=i;i+=1;children=[]
        while i<len(a) and a[i]>a[start]:
            assert a[i]==a[start]+1
            t,i=visit(i);children.append(t)
        return tuple(sorted(children)),i
    t,i=visit(0);assert i==len(a);return t

def tree_features(B,t,scaled):
    v=np.full(B.shape[0],Q(1),dtype=object);n=1
    for u in t:
        w,d=tree_features(B,u,scaled)
        v*=B@w;n+=d
    if scaled: # conventional coefficient, including exact-flow coordinate
        v/=prod(factorial(m) for m in Counter(t).values())
        v[-1]/=n
    else: # factorial-relative weight
        v[:-1]*=n
    return v,n

def log_coefficients(N,scaled):
    # lambda[k] is [z^k] z H'(z)/H(z).
    H=[Q(1,factorial(k)**2) if scaled else Q(1) for k in range(N+1)]
    lam=[Q(0)]
    for k in range(1,N+1):
        lam.append(k*H[k]-sum(lam[j]*H[k-j] for j in range(1,k)))
    return lam

def augmented(A):
    s=len(A);B=np.full((s+1,s+1),Q(0),dtype=object)
    for i,row in enumerate(A):
        for j,x in enumerate(row):B[i,j]=Q(x)
    B[-1,-1]=Q(1)
    return B

def admitted(t,cap,nonautonomous=False):
    return (cap is None or
            (sum(bool(u) if nonautonomous else 1 for u in t)<=cap
             and all(admitted(u,cap,nonautonomous) for u in t)))

def aggregate(A,b,N,scaled,cap=None,nonautonomous=False,grams=None):
    """Exact integral recurrence; cap=None unrestricted, else state degree."""
    A=[[Q(x) for x in row] for row in A];b=list(map(Q,b))
    D=lcm(*(x.denominator for row in A for x in row),*(x.denominator for x in b))
    s=len(b)+1;budget=cap if cap is not None else 0
    rows=[[(j,int(D*x)) for j,x in enumerate(row) if x] for row in A]+[[(s-1,D)]]
    w=np.array([int(D*x) for x in b]+[-D],dtype=object)
    def charge(n):return int(cap is not None and (not nonautonomous or n!=1))
    def zero():return np.zeros((s,s),dtype=object)
    def zeros():return [zero() for _ in range(budget+1)]
    def left(M):
        # Works for vectors and matrices; avoid dense products with zeros.
        if M.ndim==1:
            return np.array([sum(a*int(M[j]) for j,a in row) for row in rows],dtype=object)
        return np.array([sum((M[j]*a for j,a in row),np.zeros(M.shape[1],dtype=object))
                         for row in rows],dtype=object)
    fact=[factorial(k) for k in range(N+1)]
    def features(t):
        v=np.ones(s,dtype=object);n=1;den=1
        for u in t:
            z,d=features(u);v*=left(z);n+=d;den*=fact[d]
        if scaled:
            den*=prod(fact[r] for r in Counter(t).values())
            m,r=divmod(fact[n-1],den);assert not r
            v*=m
        v[:-1]*=n
        return v,n
    # Integer-scaled kernel coefficients.
    lam=log_coefficients(N-1,scaled)
    if scaled:lam=[x*fact[k]**2 for k,x in enumerate(lam)]
    assert all(x.denominator==1 for x in lam)
    lam=list(map(int,lam))
    extra=[zeros() for _ in range(N)];count=0
    for d in range(1,(N-1)//2+1):
        for a in level_sequences(d):
            t=shape(a)
            if not admitted(t,cap,nonautonomous):continue
            v,_=features(t)
            q=left(v);pair=np.outer(q,q);power=pair
            for k in range(2,(N-1)//d+1):
                j=k*charge(d)
                if j>budget:break
                power=power*pair
                m=1
                if scaled:
                    m,r=divmod(fact[d*k],fact[d]**k*fact[k]);assert not r
                extra[d*k][j]+=power*(d*lam[k]*m*m)
            count+=1
    forest=[zeros()]
    forest[0][0]=np.ones((s,s),dtype=object)
    logs=[zeros()];norms=[]
    for n in range(1,N+1):
        scale=np.array([n]*(s-1)+[1],dtype=object)
        gram=sum(forest[n-1],zero())*np.outer(scale,scale)
        energy=w@gram@w
        assert energy>=0
        norms.append(Q(energy,D**(2*n)*(fact[n]**2 if scaled else 1)))
        if grams is not None:
            grams[n]=(gram,D**(2*(n-1))*(fact[n]**2 if scaled else 1))
        if n==N:break
        L=extra[n];j=charge(n)
        if j<=budget:L[j]+=n*left(left(gram).T).T
        logs.append(L)
        row=zeros()
        for l in range(1,n+1):
            factor=comb(n,l)**2 if scaled else 1
            for a in range(budget+1):
                for c in range(budget+1-a):
                    row[a+c]+=factor*logs[l][a]*forest[n-l][c]
        assert all(not np.any(f%n) for f in row)
        forest.append([f//n for f in row])
    return norms,count

def class_energies(A,b,N,scaled,max_degree):
    """Exclusive user tree classes; lists of squared norms, grades 1..N."""
    assert max_degree>=1
    B=augmented(A);w=np.array(list(map(Q,b))+[Q(-1)],dtype=object)
    def sq(t):return (w@tree_features(B,t,scaled)[0])**2
    def extend(t,k):
        for _ in range(k):t=(t,)
        return t
    bushy=[sq(((),)*(n-1)) for n in range(1,N+1)]
    tall=[sq(extend((),n-1)) if n>=3 else Q(0) for n in range(1,N+1)]
    palm=[sum(sq(extend(((),)*r,n-1-r)) for r in range(2,n-1))
          for n in range(1,N+1)]
    cumulative=aggregate(A,b,N,scaled,1,True)[0]
    caterpillar=[c-a-b-p for c,a,b,p in zip(cumulative,bushy,tall,palm)]
    assert all(x>=0 for x in caterpillar)
    result={"bushy":bushy,"tall":tall,"palm":palm,"caterpillar":caterpillar}
    for degree in range(2,max_degree+1):
        total=aggregate(A,b,N,scaled,degree,True)[0]
        result[str(degree)]=[a-b for a,b in zip(total,cumulative)]
        cumulative=total
    return result

@lru_cache(None)
def direct_shapes(n):
    """Independent recursive multiset enumeration (small audit grades only)."""
    if n==1:return ((),)
    children=[(d,t) for d in range(1,n) for t in direct_shapes(d)]
    def rec(rem,lo):
        if rem==0:yield ()
        for j in range(lo,len(children)):
            d,t=children[j]
            if d>rem:break
            for more in rec(rem-d,j):yield (t,)+more
    return tuple(tuple(sorted(t)) for t in rec(n-1,0))

def direct(A,b,N,scaled,cap=None,nonautonomous=False):
    B=augmented(A)
    w=np.array(list(map(Q,b))+[Q(-1)],dtype=object)
    return [sum((w@tree_features(B,t,scaled)[0])**2 for t in direct_shapes(n) if admitted(t,cap,nonautonomous)) for n in range(1,N+1)]

def test():
    from time import perf_counter
    import json
    methods={
      "Euler": ([[0]],[1],1),
      "RK4": ([[0],[Q(1,2),0],[0,Q(1,2),0],[0,0,1,0]],[Q(1,6),Q(1,3),Q(1,3),Q(1,6)],4),
      "3/8": ([[0],[Q(1,3),0],[Q(-1,3),1,0],[1,-1,1,0]],[Q(1,8),Q(3,8),Q(3,8),Q(1,8)],4),
      "non-order-control": ([[0],[Q(-3,7),0],[Q(5,3),Q(-2,5),0]],[Q(-2,3),Q(11,7),Q(2,21)],0)
    }
    # Exact rational published outputs from an existing archived data source.
    archive=Path(__file__).parent.parent/"erk-accuracy-external-exact-high-orders"/"external-tables.json"
    for name,v in json.loads(archive.read_text()).items():
        if v["squares"]:continue
        methods[name]=([[Q(x[0]) for x in row] for row in v["A"]],
                       [Q(x[0]) for x in v["b"]],v["order"])
    counts=[1,1,2,4,9,20,48,115,286,719,1842,4766]
    for n in range(1,13):
        q=[shape(a) for a in level_sequences(n)]
        assert len(q)==counts[n-1] and set(q)==set(direct_shapes(n))
    # Independent unweighted Pólya count, also Euler's unscaled
    # squared residual norm at every grade greater than one.
    counts=[0,1]
    for n in range(2,22):
        f=sum(sum(d*counts[d] for d in range(1,k+1) if k%d==0)*counts[n-k]
              for k in range(1,n))
        assert f%(n-1)==0
        counts.append(f//(n-1))
    assert counts[-1]==35221832
    result={}
    for name,(A,b,p) in methods.items():
        print(name,flush=True);result[name]={}
        for scaled in (False,True):
            start=perf_counter()
            cap=21 if name in ("RK4","Euler","Shanks8") else max(10,p+2)
            energy,small=aggregate(A,b,cap,scaled)
            ncheck=min(10,cap)
            assert energy[:ncheck]==direct(A,b,ncheck,scaled)
            if name=="Euler" and not scaled:assert energy==[0]+counts[2:]
            assert all(x==0 for x in energy[:p])
            if p:assert energy[p]>0
            print(scaled,cap,small,"seconds",perf_counter()-start,flush=True)
            result[name]["conventional" if scaled else "relative"]={"N":cap,"enumerated_small_trees":small,"direct_exact_check_through":ncheck,"squared_norms":[str(x) for x in energy]}
    Path(__file__).with_name("replay.json").write_text(json.dumps(result,indent=2)+"\n")

if __name__=="__main__":
    from pathlib import Path
    test()
