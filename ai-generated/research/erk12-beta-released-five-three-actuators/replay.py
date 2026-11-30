"""Independent physical leaf-graft replay of both actual V10 annihilators."""
from pathlib import Path
from functools import lru_cache
from math import prod
import gzip,json,hashlib
from release import F,FP,FQ,alg,Q
@lru_cache(None)
def n(t):return 1+sum(map(n,t))
def grow(t):
    yield tuple(sorted(t+((),)))
    for i,u in enumerate(t):
        for v in grow(u):yield tuple(sorted(t[:i]+(v,)+t[i+1:]))
def roots(m):
    r=[()]
    for i in range(m):
        yield from r
        if i+1<m:r=sorted({v for u in r for v in grow(u)})
def dot(a,b):return sum(u*v for u,v in zip(a,b,strict=True))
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
def freeze(x):return tuple(map(freeze,x))
def run():
    data=gzip.decompress(Path(__file__).with_name('literal.json.gz').read_bytes())
    d=json.loads(data);alg.MOD=FP([FQ(v)for v in d['m']])
    A=[list(map(F,a))for a in d['A']]
    for j,r in enumerate(A):assert len(r)==j
    c,N0,N1,u,B=[list(map(F,d[z]))for z in ('c','nu','nu1','d','B')]
    v0,v1,v2=[list(map(F,a))for a in d['taps']];l=F(d['lam'])
    assert len(A)==19 and [sum(a,F(0))for a in A]==c
    assert A[-1][-1]==1 and c[-1]==Q(1,2) and B and l
    assert all(not a for a in N0[1:7]+N1[1:7]+u[1:7])
    assert N1==[a*b for a,b in zip(N0,c,strict=True)]
    assert A[-1]==[l*q+(B[i]if i<7 else 0)for i,q in enumerate(u)]
    V={};D={};B5=[];B6=[];T=[];witness3=False
    t=((),)*9
    u11=(t,)
    bad=freeze(d['w']);dd=(bad,bad);bush11=((),)*10
    correction=[]
    for r in roots(10):
        j=n(r)
        f=[prod((V[t][i]for t in r),start=F(1))for i in range(19)]
        D[r]=f;V[r]=[j*dot(a,f[:i])for i,a in enumerate(A)]
        assert not(dot(N0,f)or dot(N1,f))
        if j<=9:assert not dot(u,f[:-1])
        if j==7 and dot(v2,f[:12]):witness3=True
        if j<=6:
            assert not dot(v2,f[:12])
            B6.append(f)
            assert dot(B,f[:7])==c[-1]**j/j
            assert V[r][-1]==c[-1]**j
            correction.append([dot(v0,f[:len(v0)]),dot(v1,f[:len(v1)])])
        if j<=5:
            B5.append(f);assert V[r][8]==c[8]**j and not any(correction[-1])
        if j<=4:assert V[r][7]==c[7]**j
        if r==bad:assert V[r][7]!=c[7]**j
    assert len(D)==1205 and dot(u,D[t][:-1])==1
    assert [rnk([r[:k]for r in B5])for k in (7,8,9)]==[7,8,9]
    assert [rnk([r[:i]for r in B6])for i in (11,12,13)]==[11,11,12]
    assert rnk(correction)==2 and witness3 and A[8][7] and A[12][11]
    for r in (u11,dd,bush11):
        D[r]=[prod((V[t][i]for t in r),start=F(1))for i in range(19)]
    assert D[u11][-1]-10*dot(B,D[t][:7])==10*l and l
    assert not dot(N0,D[bush11])and dot(N1,D[bush11])==1 and dot(N0,D[dd])
    print('Strict 19-stage actual prefix, Φ5 ranks 7/8/9, true Φ6 rank 12, two size-six source taps plus a size-seven-only source.')
    print('Two independent actual V10 annihilators (1205 each), no surviving combination in V11; true late grade11 read.')
    print('Literal SHA-256',hashlib.sha256(data).hexdigest(),flush=True)
if __name__=='__main__':run()
