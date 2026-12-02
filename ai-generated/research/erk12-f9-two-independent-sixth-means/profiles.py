"""Direct rational original-tree audits, independent tree catalogues."""
from fractions import Fraction as F
from pathlib import Path
from functools import lru_cache
from math import prod
import json
from build import ev,integral
Z,O=F(0),F(1)
P=Path(__file__).resolve().parent
f=json.loads((P/"literal.json").read_text())
A=[list(map(F,r))for r in f["A"]]
D=[list(map(F,r))for r in f["D"]]
c=list(map(sum,A))
dot=lambda r,v:sum(a*b for a,b in zip(r,v))
pad=lambda r,n:r+[Z]*(n-len(r))
basis=lambda i,n:[F(i==j)for j in range(n)]
def rank(A):
    M=[list(row)for row in A];k=0
    for j in range(len(M[0])):
        p=next((i for i in range(k,len(M))if M[i][j]),None)
        if p is None:continue
        M[k],M[p]=M[p],M[k];u=M[k][j];M[k]=[x/u for x in M[k]]
        for i in range(k+1,len(M)):
            u=M[i][j]
            if u:M[i]=[a-u*b for a,b in zip(M[i],M[k],strict=True)]
        k+=1
        if k==len(M):break
    return k
@lru_cache(None)
def size(t):return 1+sum(map(size,t))
@lru_cache(None)
def fac(t):return size(t)*prod(map(fac,t))
@lru_cache(None)
def phi(t):
    return [prod((dot(r,phi(u))for u in t),start=O)for r in A]
@lru_cache(None)
def normalized(t):
    # Independent step normalization: derivative model X^(|t|-1).
    child=[(size(u),normalized(u))for u in t]
    return [prod((m*sum(a*v for a,v in zip(r,q))for m,q in child),start=O)
            for r in A]
def leaves(t):
    yield tuple(sorted(((),)+t))
    for j,u in enumerate(t):
        for v in leaves(u):yield tuple(sorted(t[:j]+(v,)+t[j+1:]))
def graft(n):
    out=[None,((),)]
    for k in range(2,n+1):out.append(tuple(sorted({s for t in out[-1]for s in leaves(t)})))
    return out
def multisets(n):
    def part(pool,k,j=0):
        if not k:yield ();return
        for i in range(j,len(pool)):
            if size(pool[i])>k:break
            for u in part(pool,k-size(pool[i]),i):yield (pool[i],)+u
    L=[None,((),)]
    for k in range(2,n+1):
        pool=[t for layer in L[1:]for t in layer]
        L.append(tuple(part(pool,k-1)))
    return L
def src(t,n=8):
    m=size(t)
    out=pad([-dot(row,phi(t))for row in D],n)
    out[m-1]+=F(m,fac(t))
    return out
def pmul(a,b):
    z=[Z]*(len(a)+len(b)-1)
    for j,v in enumerate(a):
        for k,w in enumerate(b):z[j+k]+=v*w
    return z
def polys():
    K=[Z,O,-F(3),F(2)]
    return pmul(K,[-F(2),F(9)]),pmul(K,[F(32),-F(150),F(45)])
def check(T,tag):
    assert [len(r)for r in A]==list(range(9)) and len(c)==9
    assert len({tuple(pad(r,9))for r in A})==9
    assert c[0]==Z and c[7]==F(1,2) and c[8]==O
    for ix in (0,7,8):
        dec=tuple(zip(*D,strict=True))
        assert [ev(v,c[ix])for v in dec]==basis(ix,9)
        assert [integral(v,c[ix])for v in dec]==pad(A[ix],9)
    assert [len(L)for L in T[1:]]==[1,1,2,4,9,20,48,115]
    for L in T[1:]:
        for t in L:
            gt=F(size(t),fac(t))
            assert phi(t)==[gt*a for a in normalized(t)]
    for L in T[1:6]:
        for t in L:assert not any(src(t))
    for L in T[1:7]:
        for t in L:
            gt=F(size(t),fac(t))
            for i in (0,7,8):assert phi(t)[i]==gt*c[i]**(size(t)-1)
    assert rank([phi(t)for L in T[1:6]for t in L])==8
    H=[src(t)for t in T[6]]
    H0=[pad(p,8)for p in polys()]
    assert rank(H)==2 and rank(H+H0)==2
    M=[[integral(p,x)for p in H0]for x in (F(1,2),O)]
    assert M==[[F(1,320),Z],[-F(3,20),F(7,4)]]
    assert M[0][0]*M[1][1]-M[0][1]*M[1][0]==F(7,1280)
    E=[H]+[[src(t)for t in T[n]if all(size(u)<=5 for u in t)]for n in (7,8)]
    assert [len(s)for s in E]==[20,28,47]
    for arr in E:
        for p in arr:
            assert all(not ev(p,x)for x in (Z,F(1,2),O))
    assert [rank(sum(E[:i],[]))for i in (1,2,3)]==[2,4,5]
    for n in (6,7):
        for u in T[n]:
            a=src(u);b=src((u,))
            p=[Z]+[x/F(i+1)for i,x in enumerate(a)]
            assert all(ev(b,x)==ev(p,x)for x in (Z,F(1,2),O))
    print(tag+": exact 17 dense, 37 actual truthful, eligible 20/28/47 with ranks 2/4/5")
    print(tag+": 68 real unary contact identities and true mean determinant 7/1280")
if __name__=="__main__":
    check(graft(8),"leaf graft")
    check(multisets(8),"root multiset")
