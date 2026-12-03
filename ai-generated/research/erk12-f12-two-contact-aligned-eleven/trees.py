"""Two independent literal rooted enumerations and actual source checks."""
from fractions import Fraction as F
from math import prod
from functools import lru_cache
from literal import build,rank,zero,dot,val,ar,Z,O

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
    A,b,(D11,D,old,Q,P3)=build()
    p=read(A)
    nfail=0
    sz=0
    fails=[]
    V=[]
    K7=[];K8=[];K9=[];Fsafe=[]
    for n,L in enumerate(enum(12)[1:],1):
        for tau in L:
            v=p(tau)
            res=dot(v,b)-O/density(tau)
            if n<=11:
                zero(res)
                sz+=1
            elif 0 not in res:
                nfail+=1
                fails.append((key(tau),res))
            if n<=7:
                V.append(v[:12])
            if n<=6:
                g=O*n/density(tau)
                for j,r in enumerate(D):zero(dot(r,v[:len(r)])-(g if j+1==n else Z))
                zero(dot(Q[2],v[:12]))
            if n==7 and all(size(u)<=5 for u in tau):
                h0=[-dot(r,v[:len(r)])for r in D11]+[O*n/density(tau)]
                h1=[-dot(r,v[:len(r)])for r in D]
                h1[-1]+=O*n/density(tau)
                Fsafe.append(h1+[dot(Q[2],v[:12])])
            if n<=9 and all(size(u)<=6 for u in tau):
                d=[dot(r,v[:len(r)])for r in D]
                assert len(v)==19
                c=[v[i]-val(d,sum(A[i]))for i in range(12,19)]
                zero(c[5])
                K9.append(c[:5])
                if n<=8:K8.append(c[:5])
                if n<=7:K7.append(c[:5])
    assert [rank(V[:j])for j in (17,37,85)]==[8,11,12]
    assert rank(Fsafe)==2 and rank([r[:-1]for r in Fsafe])==1
    assert [rank(k)for k in (K7,K8,K9)]==[2,4,5]
    assert sz==3047 and fails
    code,error=min(fails,key=lambda a:a[0])
    print(label,"3047 ordinary through-eleven enclosures, size-12 strict failures",nfail)
    print(label,"first strict failure",code,error.str(27))
    print(label,"actual offsite eligible ranks 2/4/5; true physical ranks 8/11/12; independent safe seventh mode")
    return code,error,nfail

if __name__=="__main__":
    code,a,n=check("graft",graft,phi_stage)
    c,b,m=check("multisets",multi,phi_vec)
    assert code==c and n==m and 0 in a-b
