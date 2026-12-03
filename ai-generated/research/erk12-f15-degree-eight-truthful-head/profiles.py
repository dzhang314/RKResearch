"""Two independent literal rooted enumerations and actual source checks."""
from math import prod
from functools import lru_cache
from front import front,rank,zr as zero,dot,val,ar,pad,Z,O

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
    through=[];ss=[[]for j in range(11)];all7=[];safe10=[];h7=[]
    eligible=[[]for j in range(11)]
    for n,seq in enumerate(enum(10)[1:],1):
        for t in seq:
            safe=all(size(u)<=5 for u in t)
            if n>8 and not safe:continue
            phi=get(t)
            g=O*n/density(t)
            ph=[dot(r,phi)for r in D]
            ds=[dot(r,phi)for r in q[2:]]
            d=[-u for u in ph]+[Z]*(max(9,n)-len(ph))
            d[n-1]+=g
            if n<=7:through.append(phi)
            if n<=6:
                for u in ds+d:zero(u)
            if n<=7:
                for i,z in zip(range(11,15),old[-4:],strict=True):zero(phi[i]-g*z**(n-1))
            if n==7:all7.append(ds)
            if n in (7,8) and max((size(u)for u in t),default=0)<=6:
                eligible[n].append(d)
            if safe:
                ss[n].append(ds)
                if n<=9:
                    for u in d:zero(u)
                else:
                    for c in old:zero(val(d,c))
                    safe10.append(d)
            if safe and n==7:h7.append([dot(mu[5][2:],ds)])
    dims=[rank(through[:n])for n in (17,37,85)]
    ds=[rank(sum(ss[7:n+1],[]))for n in (7,8,9)]
    ee=[rank(sum(eligible[7:n+1],[]))for n in (7,8)]
    print(label,"physical ranks",dims,"safe delay ranks",ds,"all grade-seven delay rank",rank(all7))
    print(label,"safe discrepancy zero through 9; safe size-10 exact cardinal support count",len(safe10),", rank",rank(safe10))
    print(label,"true h first safe high response at grade",7 if rank(h7) else "later","; true eligible discrepancy ranks",ee)
    assert len(through)==85 and dims[:2]==[8,11] and dims[-1]==15
    assert ds==[2,3,4] and rank(all7)==4 and rank(h7)==1 and rank(safe10)==1
if __name__=="__main__":check("graft",graft,phi_stage);check("multisets",multi,phi_vec)
