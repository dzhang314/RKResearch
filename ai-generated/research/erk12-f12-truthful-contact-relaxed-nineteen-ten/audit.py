"""Recurse on all actual trees, separately by leaf graft and multiplicities."""
from contact import build, rk, dot, poly, O, Z, F
from functools import lru_cache
from decimal import Decimal, localcontext
from math import prod

def graft(n):
    def insert(t):
        yield tuple(sorted(t+((),)))
        for i,a in enumerate(t):
            for v in insert(a):
                yield tuple(sorted(t[:i]+(v,)+t[i+1:]))
    arr=[[],[()]]
    for j in range(2,n+1):
        arr.append(sorted(set(v for t in arr[j-1] for v in insert(t))))
    return arr

def multiset(n):
    arr=[[],[()]]
    bank=[(1,())]
    def partition(k,lo):
        if k==0:
            yield ()
        else:
            for i in range(lo,len(bank)):
                j,t=bank[i]
                if j>k:break
                for child in partition(k-j,i):
                    yield (t,)+child
    for j in range(2,n+1):
        arr.append(list(partition(j-1,0)))
        bank += [(j,t) for t in arr[j]]
    return arr

@lru_cache(None)
def size(t):return 1+sum(size(v) for v in t)
@lru_cache(None)
def density(t):return size(t)*prod(density(v) for v in t)
def key(t):return "["+"".join(sorted(map(key,t)))+"]"

def per_stage(A):
    @lru_cache(None)
    def Phi(t,i):
        return prod((sum(a*Phi(u,j) for j,a in enumerate(A[i])) for u in t),start=O)
    return lambda t: [Phi(t,i) for i in range(len(A))]

def all_stage(A):
    @lru_cache(None)
    def Phi(t):
        ch=[Phi(v) for v in t]
        return [prod((sum(a*b for a,b in zip(row,p)) for p in ch),start=O) for row in A]
    return Phi

def verify(A,b,S,name,enum,rec):
    tree=enum(11); phi=rec(A)
    assert list(map(len,tree[1:]))==[1,1,2,4,9,20,48,115,286,719,1842]
    seen=set(); total=0; errs=[]; pr6=[]; pr7=[]; high=set()
    D,Q,raw,ids,old,N,ds=[S[k] for k in "D Q raw ids old N ds".split()]
    contact=12+raw.index(S["h"])
    different=[]
    qrow=lambda p: [dot(q,p[:12]) for q in Q]
    for j,T in enumerate(tree[1:],1):
        for t in T:
            k=key(t); assert k not in seen
            seen.add(k)
            p=phi(t)
            if p[contact]!=p[11]:different.append((j,k,p[contact]-p[11]))
            dec=[dot(a,p[:12]) for a in D]
            q=qrow(p)
            f=[p[12+i]-poly(dec,c) for i,c in enumerate(raw)]
            if j<=6:
                unit=F(j,density(t))
                assert dec==[unit if i+1==j else Z for i in range(6)]
                assert f==[Z]*7
                for i,c in zip(ids+[12+j for j in range(7)],old+raw):
                    assert p[i]==unit*c**(j-1)
                if j<=5:assert q==[Z]*3
                else:
                    assert q[2]==0
                    pr6.append(q[:2])
            if j==7:
                pr7.append(f[:6])
                if all(size(v)<=5 for v in t):
                    high.add(F(density(t),7)*q[2])
            if j<=8:assert dot(ds[1],f)==0
            if j<=7:assert dot(ds[2],f)==0
            if j<=6:assert dot(ds[3],f)==0
            dx=dot(b,p)-O/density(t)
            if j<=10:
                assert dx==0,(name,j,k,dx)
                total+=1
            elif dx:
                errs.append((k,dx))
    assert min(row[0] for row in different)==7
    assert next(d for j,k,d in different if j==7 and k=="[[[][][][][]]]")>0
    assert rk(pr6)==2 and rk(pr7)==3 and len(high)>=2
    assert total==1205 and errs
    k,dx=min(errs)
    assert k=="["*11+"]"*11
    with localcontext() as c:
        c.prec=25
        short=Decimal(dx.numerator)/Decimal(dx.denominator)
    print(name,"old size-six two independent; actual size-seven rank 3; genuine size-seven high signal; contact first differs in size seven")
    print(name,1205,"original conditions exactly through 10; size-11",1842,"fail",len(errs),"first",k,format(short,".21g"))

if __name__=="__main__":
    A,b,S=build()
    verify(A,b,S,"leaf-graft",graft,per_stage)
    verify(A,b,S,"multisets",multiset,all_stage)
