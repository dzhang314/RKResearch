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



def check(label,enum,reads):
    A,D,q,old,mu=front()
    get=reads(A)
    through=[];safe7=[];safe8=[];d7=[];s9=[];h8=[]
    ff7=[];ff8=[]
    n0=[0]*4
    for n,seq in enumerate(enum(9)[1:],1):
        for t in seq:
            safe=all(size(u)<=5 for u in t)
            if n>7 and n>8 and not safe:continue
            phi=get(t)
            g=O*n/density(t)
            ph=[dot(r,phi)for r in D]
            ds=[dot(r,phi)for r in q[2:]]
            d=[-u for u in ph]+[Z]*(max(8,n)-len(ph))
            d[n-1]+=g
            if n<=7:through.append(phi)
            if n<=6:
                n0[0]+=1
                for u in ds:zero(u)
                for u in d:zero(u)
            if n<=7:
                for i,z in zip((12,13),old[-2:],strict=True):zero(phi[i]-g*z**(n-1))
                if n<=6 or safe:zero(phi[11]-g*old[-3]**(n-1))
            if n==7:d7.append(ds)
            if n in (7,8) and max((size(u)for u in t),default=0)<=6:
                (ff7 if n==7 else ff8).append(d)
            if safe and n in (7,8):
                for u in d:zero(u)
                if n==7:
                    n0[1]+=1
                    safe7.append(ds)
                    zero(dot(mu[5][2:],ds))
                else:
                    n0[2]+=1
                    h8.append([dot(mu[5][2:],ds)])
                    safe8.append(ds)
            if safe and n==9:
                n0[3]+=1
                for c in old:zero(val(d,c))
                s9.append(d)
    assert [rank(through[:i])for i in (17,37,85)]==[8,11,14]
    print(label,"recorded actual delays grade 7",rank(d7),"safe ranks",rank(safe7),rank(safe7+safe8))
    assert rank(d7)==3 and rank(safe7)==2 and rank(safe7+safe8)==3 and rank(h8)==1 and rank(s9)==1
    assert rank(ff7)==2 and rank(ff7+ff8)==3
    assert n0[:3]==[37,28,47]
    print(label,"full old profile ranks 8/11/14; safe literal discrepancies zero through 8")
    print(label,"h higher-delay safe response first occurs at size 8; actual three delays already live on all size-7 inputs")
    print(label,"safe size-9 original count",n0[3],"nonzero genuine K8 source; eligible cumulative original ranks 2/3")

if __name__=="__main__":check("graft",graft,phi_stage);check("multisets",multi,phi_vec)
