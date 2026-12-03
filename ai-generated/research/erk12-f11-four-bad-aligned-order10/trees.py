"""Two literal original-tree audits and separate head primitive checks."""
from math import prod
from functools import lru_cache
from build import build,Z,O
from arithmetic import zero,rank_lower,dot,I,pval
from flint import arb

def append_leaf(t):
    yield tuple(sorted(t+((),)))
    for i,u in enumerate(t):
        for v in append_leaf(u):
            yield tuple(sorted(t[:i]+(v,)+t[i+1:]))
def graft(n):
    l=[[],[()]]
    for k in range(2,n+1):
        l.append(sorted({u for t in l[-1]for u in append_leaf(t)}))
    return l
def multisets(n):
    ret=[[],[()]]
    bank=[(1,())]
    def gen(i,k):
        if k==0:
            yield ()
        else:
            for j in range(i,len(bank)):
                d,v=bank[j]
                if d>k:break
                for u in gen(j,k-d):yield(v,)+u
    for k in range(2,n+1):
        ret.append(list(gen(0,k-1)))
        bank.extend((k,t)for t in ret[k])
    return ret

@lru_cache(None)
def size(t):
    return 1+sum(size(u)for u in t)

@lru_cache(None)
def density(t):
    return size(t)*prod(density(u)for u in t)

def stage_fp(A):
    @lru_cache(None)
    def phi(t):
        p=[phi(u)for u in t]
        return [prod((sum(a*b for a,b in zip(r,v))for v in p),start=O)for r in A]
    return phi

def child_read(A):
    @lru_cache(None)
    def phi(t,i):
        v=O
        for u in t:
            v*=sum((a*phi(u,j)for j,a in enumerate(A[i])),Z)
        return v
    return lambda t:[phi(t,i)for i in range(len(A))]

def compact(t):
    return "["+"".join(sorted(compact(u)for u in t))+"]"

A,b,D,contrasts,mu,old,Q,T,d1=build()
f=child_read(A[:11])
V=[]; H=[]; qcol=[]
for n,L in enumerate(graft(7)[1:],1):
    for t in L:
        g=O*n/density(t)
        v=f(t)
        if n<=6:
            V.append(v)
            model=[g if k+1==n else Z for k in range(6)]
            for d,m in zip(D,model,strict=True):zero(dot(d,v)-m)
            for i,c in zip((7,8,9,10),old,strict=True):
                zero(v[i]-g*c**(n-1))
                if n<=5:zero(sum(r*w for r,w in zip(A[i],v))-I(model,c))
            if n==6:qcol.append([dot(a,v)for a in contrasts])
        if n==7 and all(size(u)<=5 for u in t):
            h=[-dot(d,v)for d in D]+[g]
            for c in [Z]+old:zero(pval(h,c))
            H.append(h)
assert len(V)==37 and rank_lower(V)==11 and rank_lower(qcol)==2 and rank_lower(H)==2
print("literal head: 37 exact dense-six models; 11/2/2 physical ranks; all five exact scalar evaluation sites and safe size-seven rank two")

fail=[]
for label,enum,phi in (("graft",graft,child_read(A)),("multisets",multisets,stage_fp(A))):
    bad=[]; cnt=0
    for n,L in enumerate(enum(11)[1:],1):
        for t in L:
            e=dot(phi(t),b)-O/density(t)
            if n<=10:zero(e);cnt+=1
            elif 0 not in e:bad.append((compact(t),e))
    assert cnt==1205 and len(bad)==959
    key=min(k for k,e in bad)
    err=next(e for k,e in bad if k==key)
    fail.append((key,err))
    print(label,"1205 through ten; strict size-11 failures",len(bad),
          "first lexicographic",key,err.str(22))
assert fail[0][0]==fail[1][0] and 0 in fail[0][1]-fail[1][1]
