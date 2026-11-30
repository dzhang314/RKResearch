"""Independent exact original-row check, by rooted leaf grafting."""
from pathlib import Path
from functools import lru_cache
from math import prod
import gzip,hashlib,json,sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'erk12-beta-virtual-five-three-family-ten'))
import algebraic as alg
from algebraic import F,FP,FQ
@lru_cache(None)
def n(t):return 1+sum(map(n,t))
def grow(t):
    yield tuple(sorted(t+((),)))
    for j,u in enumerate(t):
        for v in grow(u):yield tuple(sorted(t[:j]+(v,)+t[j+1:]))
def alltrees(m):
    r=[()]
    for i in range(m):
        yield from r
        if i+1<m:r=sorted({v for u in r for v in grow(u)})
def freeze(t):return tuple(map(freeze,t))
def dot(a,b):return sum(u*v for u,v in zip(a,b,strict=True))
def calculate(A,r):
    U={};V={}
    for t in r:
        f=[prod((U[u][i]for u in t),start=F(1))for i in range(19)]
        V[t]=f;U[t]=[n(t)*dot(a,f[:i])for i,a in enumerate(A)]
    return V
def rnk(M):
    a=[list(r)for r in M];s=0
    for j in range(len(a[0])):
        i=next((i for i in range(s,len(a))if a[i][j]),None)
        if i is None:continue
        a[s],a[i]=a[i],a[s]
        v=a[s][j];a[s]=[u/v for u in a[s]]
        for i in range(s+1,len(a)):
            u=a[i][j]
            if u:a[i]=[z-u*w for z,w in zip(a[i],a[s],strict=True)]
        s+=1
    return s
def run(name):
    data=gzip.decompress(Path(__file__).with_name(name).read_bytes())
    d=json.loads(data);alg.MOD=FP([FQ(v)for v in d['m']])
    A=[list(map(F,a))for a in d['A']]
    c,nu,tap,con=[list(map(F,d[k]))for k in ('c','nu','d','v')]
    w=freeze(d['w']);T=list(alltrees(10));j=len(con)-1;g=n(w)
    assert g in (7,8) and j==g+7 and all(len(r)==i for i,r in enumerate(A))
    assert [sum(r,F(0))for r in A]==c
    assert c[13]==c[j] and A[j][j-1]==1 and not nu[j] and nu[13] and not nu[11]
    assert [a+b for a,b in zip(A[13]+[F(0)]*(j-13),tap,strict=True)]==A[j]
    assert all(A[i][j]for i in range(j+1,19))
    V=calculate(A,T)
    assert len(V)==1205 and all(not dot(nu,f)for f in V.values())
    assert all(not dot(tap,f[:j])for t,f in V.items()if n(t)<=g-1)
    assert all(not dot(con,f[:j+1])for t,f in V.items()if n(t)<=g)
    assert dot(con,V[(w,)][:j+1])==g*dot(tap,V[w][:j]) and dot(tap,V[w][:j])
    assert rnk([f[:14]for t,f in V.items()if n(t)<=7])==14
    if g==8:
        assert rnk([f[:15]for t,f in V.items()if n(t)<=7])==14
        assert rnk([f[:15]for t,f in V.items()if n(t)<=8])==15
    assert [rnk([f for t,f in V.items()if n(t)<=k])for k in (7,8,9,10)]==([14,15,17,18]if g==8 else [14,16,17,18])
    def erase(r,i):
        if i<=j:return r
        o=list(r);o[13]+=o[j];o[j]=F(0);return o
    VW=calculate([erase(r,i)for i,r in enumerate(A)],[t for t in T if n(t)<=g+2])
    assert all(VW[t]==V[t]for t in VW if n(t)<=g+1)
    y=((w,),)
    assert all(VW[y][i]!=V[y][i]for i in range(j+1,19))
    print('Independent original-row replay: 1205 exact V10 checks; true size',g+1,'twin difference and size',g+2,'outward transfer.')
    print('Literal SHA-256',hashlib.sha256(data).hexdigest(),flush=True)
if __name__=='__main__':
    for name in ('literal.json.gz','literal-late.json.gz'):run(name)
