"""Independent original full rooted recursions, with strict size-twelve separation."""
from at5_physical import build
from at5_bound import A,zr
from bad_ingress import graft,multiset
from functools import lru_cache
from itertools import combinations
from math import prod
from collections import Counter
O=A(1);Z=A(0)

@lru_cache(None)
def size(t):return 1+sum(size(u)for u in t)
@lru_cache(None)
def dens(t):return size(t)*prod(dens(u)for u in t)
def name(t):return "["+"".join(sorted(map(name,t)))+"]"
def dot(x,y):return sum((a*b for a,b in zip(x,y)),Z)
def val(p,c):
    h=Z
    for x in reversed(p):h=h*c+x
    return h
def det(a,b):return a[0]*b[1]-a[1]*b[0]

def scalar_stages(A0):
    @lru_cache(None)
    def phi(t,i):
        return prod((sum((u*phi(c,j)for j,u in enumerate(A0[i])),Z)for c in t),start=O)
    return lambda t:[phi(t,i)for i in range(len(A0))]
def vector_stages(A0):
    @lru_cache(None)
    def phi(t):
        ch=[phi(u)for u in t]
        return [prod((dot(row,x)for x in ch),start=O)for row in A0]
    return phi

def verify(A0,b,S,enum,rec,tag):
    q=rec(A0);tree=enum(12)
    assert [len(t)for t in tree[1:]]==[1,1,2,4,9,20,48,115,286,719,1842,4766]
    D,Q,c,ds=[S[u]for u in ("D","Q","c","ds")]
    seen=set();n=0;bad=[];diff=[];F6=[];F7=[];high=[]
    for j,trees in enumerate(tree[1:],1):
        for t in trees:
            code=name(t)
            assert code not in seen
            seen.add(code)
            p=q(t)
            dec=[dot(row,p[:12])for row in D]
            f=[p[12+i]-val(dec,x)for i,x in enumerate(c)]
            if 0 not in p[S["rawx"]]-p[S["oldx"]]:diff.append((j,code))
            if j<=6:
                g=A(j)/dens(t)
                for k,x in enumerate(dec):zr(x-(g if k+1==j else Z))
                for x in f:zr(x)
            if j==6:
                tests=[dot(a,p[:12])for a in Q]
                zr(tests[2]);F6.append(tests[:2])
            if j==7:
                F7.append(f[:6])
                if all(size(v)<=5 for v in t):high.append(dot(Q[2],p[:12]))
            if j<=9:zr(dot(ds[1],f))
            if j<=8:zr(dot(ds[2],f))
            if j<=7:zr(dot(ds[3],f))
            err=dot(b,p)-O/dens(t)
            if j<=11:zr(err);n+=1
            elif 0 not in err:bad.append((code,err))
    assert min(diff)[0]==7 and n==3047 and bad
    assert any(0 not in det(a,b)for a,b in combinations(F6,2))
    assert any(0 not in a[i]*b[j]-a[j]*b[i]for a,b in combinations(F7,2)
               for i,j in combinations(range(6),2))
    assert any(0 not in q for q in high)
    code,v=min(bad,key=lambda p:p[0])
    assert code=="["*12+"]"*12 and 0 not in v
    print(tag,"3047 through eleven, exact by true covariance; size-twelve census",4766,"separated",len(bad))
    print(tag,"first actual chain failure",v.str(26),"penultimate x differs from old first in size seven")
if __name__=="__main__":
    A0,b,S=build()
    verify(A0,b,S,graft,scalar_stages,"leaf-graft")
    verify(A0,b,S,multiset,vector_stages,"multisets")
