"""Two fully exact literal recursions on the new signed earlier contact."""
from bad_raw import build,sign
from bad_ingress import Z,O,q,rnk,dot,val,lo,hi,poly
from bad_ingress import graft,multiset
from functools import lru_cache
from math import prod

@lru_cache(None)
def size(t):return 1+sum(size(u)for u in t)
@lru_cache(None)
def density(t):return size(t)*prod(density(u)for u in t)
def key(t):return "["+"".join(sorted(map(key,t)))+"]"

def per_stage(A):
    @lru_cache(None)
    def phi(t,i):
        return prod((sum((a*phi(u,j)for j,a in enumerate(A[i])),Z)for u in t),start=O)
    return lambda t:[phi(t,i)for i in range(len(A))]
def all_stage(A):
    @lru_cache(None)
    def phi(t):
        ch=[phi(u)for u in t]
        return [prod((dot(r,v)for v in ch),start=O)for r in A]
    return phi

def replay(A,b,S,enum,rec,tag):
    P=rec(A);trees=enum(11);err=[];count=0;diff=[];seen=set()
    assert [len(t)for t in trees[1:]]==[1,1,2,4,9,20,48,115,286,719,1842]
    Q,D,raw,old,ids,ds=(S[j]for j in "Q D raw old ids ds".split())
    low=[];v7=[];high=False
    for n,tt in enumerate(trees[1:],1):
        for t in tt:
            k=key(t);assert k not in seen;seen.add(k)
            v=P(t); pv=[dot(a,v[:12])for a in D]
            if v[S["contact"]]!=v[S["oldcontact"]]:diff.append((n,k))
            f=[v[12+i]-val(pv,c)for i,c in enumerate(raw)]
            if n<=6:
                g=q(n,density(t))
                assert pv==[g if j+1==n else Z for j in range(6)] and f==[Z]*7
                assert all(v[i]==g*c**(n-1)for i,c in zip(ids,old,strict=True))
            if n==6:
                q0=[dot(w,v[:12])for w in Q];assert not q0[2]
                low.append(q0[:2])
            if n==7:
                v7.append(f[:6])
                if max(map(size,t))<=5:high=bool(high or dot(Q[2],v[:12]))
            if n<=8:assert not dot(ds[1],f)
            if n<=7:assert not dot(ds[2],f)
            r=dot(b,v)-q(1,density(t))
            if n<=10:
                assert not r,(tag,n,k)
                count+=1
            elif r:err.append((k,r))
    assert min(diff)[0]==7 and rnk(low)==2 and rnk(v7)==2 and high
    k,r=min(err)
    assert k=="["*11+"]"*11 and r
    assert sign(r+q(1039,10**9))==1 and sign(r+q(1038,10**9))==-1
    print(tag,"1205 exactly through ten; order-11 nonzero",len(err),"of",1842,"first",k,"defect in (-1039,-1038)/10^9")
    print(tag,"two independent actual size-six/seven directions; original high and earlier contact difference live at size seven")
    assert count==1205

if __name__=="__main__":
    A,b,S=build()
    replay(A,b,S,graft,per_stage,"leaf-graft")
    replay(A,b,S,multiset,all_stage,"multisets")
