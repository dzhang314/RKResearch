"""Independent exact rooted audits of the physical forward bank."""
from functools import lru_cache
from math import prod
from pathlib import Path
import json
from build import Q,Z,O,z,pad,ev,ip,pmul,dot,rank,K,J,U,projection

P=Path(__file__).resolve().parent
d=json.loads((P/"literal.json").read_text())
A=[[Q(q)for q in row]for row in d["A"]]; D=[[Q(q)for q in row]for row in d["D"]]
C=list(map(sum,A)); ids=(0,7,8,9)
basis=lambda i:[Q(i==j)for j in range(10)]
HA=projection(pmul(K,[Q(-4),Q(9)]))
HB=projection(pmul(K,[Q(128),Q(-300),Q(45)]))

@lru_cache(None)
def size(t):return 1+sum(map(size,t))
@lru_cache(None)
def density(t):return size(t)*prod(map(density,t))

def leaves(t):
    yield tuple(sorted(((),)+t))
    for i,s in enumerate(t):
        for u in leaves(s):yield tuple(sorted(t[:i]+(u,)+t[i+1:]))
def graft(n):
    L=[None,((),)]
    for _ in range(2,n+1):L.append(tuple(sorted({u for t in L[-1]for u in leaves(t)})))
    return L
def multi(n):
    def part(P,n,k=0):
        if n==0:yield ();return
        for i in range(k,len(P)):
            s=P[i]
            if size(s)>n:break
            for u in part(P,n-size(s),i):yield (s,)+u
    L=[None,((),)]
    for n in range(2,n+1):
        P=[s for w in L[1:]for s in w];L.append(tuple(part(P,n-1)))
    return L
@lru_cache(None)
def original(t):
    sons=[original(u)for u in t]
    return [prod((dot(row,x[:i])for x in sons),start=O)for i,row in enumerate(A)]
@lru_cache(None)
def normal(t):
    sons=[(size(u),normal(u))for u in t]
    return [prod((m*sum(a*x[j]for j,a in enumerate(row))for m,x in sons),start=O)for row in A]

def run(kind,T,phi,is_normal):
    assert [len(l)for l in T[1:]]==[1,1,2,4,9,20,48]
    assert [len(r)for r in A]==list(range(10))
    assert len({tuple(pad(row,10))for row in A})==10
    assert [C[j]for j in ids]==[Z,O,Q(2),z]
    dec=list(zip(*D,strict=True))
    for j in ids:
        assert [ev(r,C[j])for r in dec]==basis(j)
        assert [ev(ip(r),C[j])for r in dec]==pad(A[j],10)
    def src(t):
        n=size(t);p=pad([-dot(row,phi(t))for row in D],max(n,7))
        p[n-1]+=O if is_normal else Q(n,density(t))
        return p
    for L in T[1:6]:
        for t in L:assert not any(src(t))
    assert rank([phi(t)for L in T[1:6]for t in L])==8
    assert rank([phi(t)for L in T[1:7]for t in L])==10
    for L in T[1:7]:
        for t in L:
            nom=O if is_normal else Q(size(t),density(t))
            assert all(phi(t)[j]==nom*C[j]**(size(t)-1)for j in ids)
    H=[src(t)for t in T[6]]
    assert rank(H)==rank(H+[HA,HB])==2
    E=[src(t)for t in T[7] if all(size(u)<=5 for u in t)]
    assert len(E)==28 and rank(H+E)==3
    for n in range(8,12):
        E.append(src(((),)*(n-1)))
        assert rank([pad(p,n)for p in H+E])==n-4
    for p in H+E:
        assert all(not ev(p,C[j])for j in ids)
    for t in T[6]+T[7]:
        v=src((t,));p=ip(src(t))
        for j in ids:
            m=size(t) if is_normal else 1
            assert ev(v,C[j])==m*ev(p,C[j])
    W=[[ev(ip(p),C[j])for p in (HA,HB)]for j in (7,8,9)]
    assert W[:2]==[[Q(1,20),Z],[Q(-12,5),Q(56)]]
    assert W[2]==[Q(-261,320),Q(2655,128)]
    assert W[0][0]*W[1][1]-W[0][1]*W[1][0]==Q(14,5)
    print(kind+": strict 10, four arbitrary-input contacts, true dense-five 17, H6 rank 2, eligible union ranks 3..7")
    print(kind+": true independent old primitive means with det 14/5; actual unary contact checks")
if __name__=="__main__":
    run("leaf graft",graft(7),normal,True)
    run("root multiset",multi(7),original,False)
