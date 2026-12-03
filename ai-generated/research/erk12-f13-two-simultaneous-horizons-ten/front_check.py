"""Two independent literal rooted enumerations and actual source checks."""
from fractions import Fraction as F
from math import prod
from functools import lru_cache
from lit import front,rank,zero,dot,val,ar,pad,Z,O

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



def check(label,enum,read):
    A,D13,q,old,mu=front()
    V=[];safe7=[];safe8=[];low=[];full7=[];full8=[]
    get=read(A)
    nr=[0,0,0,0]
    for n,L in enumerate(enum(8)[1:],1):
        for t in L:
            sizes=[size(u)for u in t]
            if n>=8 and any(k>6 for k in sizes):continue
            phi=get(t)
            g=O*n/density(t)
            pr=[dot(r,phi)for r in D13]
            if n<=7:V.append(phi)
            if n<=6:
                nr[0]+=1
                for j,u in enumerate(pr):zero(u-(g if j==n-1 else Z))
                zero(dot(q[2],phi));zero(dot(q[3],phi))
                if n==6:low.append([dot(u,phi)for u in q[:2]])
            if n<=7:zero(phi[-1]-g*old[-1]**(n-1))
            if n<=7:zero(phi[-2]-g*old[-2]**(n-1))
            if n==7:
                nr[1]+=1
                f=[-v for v in pr]
                f[6]+=g
                full7.append(pad(f,8))
            if n==7 and all(k<=5 for k in sizes):
                nr[2]+=1
                for j,u in enumerate(pr):zero(u-(g if j==6 else Z))
                safe7.append([dot(q[2],phi),dot(q[3],phi)])
            if n==8:
                f=[-v for v in pr]+[g]
                full8.append(f)
                if all(k<=5 for k in sizes):
                    nr[3]+=1
                    for c in old:zero(val(f,c))
                    safe8.append(f)
    assert nr==[37,48,28,47]
    assert [rank(V[:i])for i in (17,37,85)]==[8,11,13]
    assert rank(low)==2 and rank(safe7)==2 and rank(safe8)==1
    assert rank(full7)==2 and rank(full7+full8)==5
    print(label,"37 true dense-six inputs / 85 physical profiles; ranks 8/11/13")
    print(label,"28 safe-seventh discrepancies exactly zero; two independent physical seventh contrasts")
    print(label,"47 safe-eighth profiles and rank one; actual eligible cumulative ranks 2/5 at sizes seven/eight")

if __name__=="__main__":
    check("graft",graft,phi_stage)
    check("multisets",multi,phi_vec)
