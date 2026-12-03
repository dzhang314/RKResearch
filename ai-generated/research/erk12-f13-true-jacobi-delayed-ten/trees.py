"""Two independent literal rooted enumerations and actual source checks."""
from fractions import Fraction as F
from math import prod
from functools import lru_cache
from physical import front,rank,zero,dot,val,ar,pad,Z,O

def graft(n):
    def add(t):
        yield tuple(sorted(t+((),)))
        for i,a in enumerate(t):
            for v in add(a):yield tuple(sorted(t[:i]+(v,)+t[i+1:]))
    L=[[],[()]]
    for k in range(2,n+1):
        L.append(sorted({v for t in L[-1]for v in add(t)}))
    return L

def multi(n):
    L=[[],[()]]
    bank=[(1,())]
    def part(m,lo):
        if m==0:yield ()
        else:
            for i in range(lo,len(bank)):
                j,t=bank[i]
                if j>m:break
                for a in part(m-j,i):yield(t,)+a
    for k in range(2,n+1):
        L.append(list(part(k-1,0)))
        bank.extend((k,t)for t in L[-1])
    return L
@lru_cache(None)
def size(t):return 1+sum(size(u)for u in t)
@lru_cache(None)
def density(t):return size(t)*prod(density(u)for u in t)
def key(t):return "["+"".join(sorted(map(key,t)))+"]"

def phi_stage(A):
    @lru_cache(None)
    def phi(t,i):
        return prod((sum(a*phi(u,j)for j,a in enumerate(A[i]))for u in t),start=O)
    return lambda t:[phi(t,i)for i in range(len(A))]
def phi_vec(A):
    @lru_cache(None)
    def phi(t):
        ch=[phi(u)for u in t]
        return [prod((dot(r,v[:len(r)])for v in ch),start=O)for r in A]
    return phi



from physical import build,nz
def claim(label,enum,read):
    A,b,G=build()
    budgets=[1,1,2,4,9,20,48,115,286,719,1842]
    get=read(A)
    en=enum(11)
    assert list(map(len,en[1:]))==budgets
    no=sum(map(len,en[1:11]))
    chain=()
    bad=0
    for n,L in enumerate(en[1:],1):
        for t in L:
            r=dot(b,get(t))-O/density(t)
            if n<=10:zero(r)
            elif 0 not in r:bad+=1
        chain=(chain,)
    t=chain[0]
    r=dot(b,get(t))-O/density(t)
    assert nz(r)
    assert no==1205 and bad>0
    print(label,no,"ordinary conditions through ten; separated size-eleven failures",bad)
    print(label,"size-eleven chain",r.str(30),"radius <",r.rad().str(6))
    return bad

if __name__=="__main__":assert claim("graft",graft,phi_stage)==claim("multisets",multi,phi_vec)
