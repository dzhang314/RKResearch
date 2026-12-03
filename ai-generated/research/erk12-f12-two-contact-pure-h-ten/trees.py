"""Two independent literal rooted enumerations and actual source checks."""
from fractions import Fraction as F
from math import prod
from functools import lru_cache
from build import build,frame,active_old,dot,val,Z,O
import sympy as S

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
        return [prod((dot(r,v)for v in ch),start=O)for r in A]
    return phi

def check(label,enum,read):
    A,b=build()
    p=read(A)
    a,Do,D,old,mu,q,cor=active_old()
    V=[];H=[];Hs=[];H8=[]
    seen=0
    fails=[]
    for n,L in enumerate(enum(11)[1:],1):
        for t in L:
            v=p(t)
            defect=dot(v,b)-F(1,density(t))
            if n<=10:
                assert defect==0,(n,key(t),defect)
                seen+=1
            elif defect:fails.append((key(t),defect))
            if n<=7:V.append(v[:12])
            if n<=6:
                g=F(n,density(t))
                assert [dot(r,v)for r in D]==[g if j==n-1 else Z for j in range(7)]
                assert dot(q[2],v)==0
            if n==7 and all(size(u)<=5 for u in t):
                olddef=[-dot(r,v)for r in Do]+[F(n,density(t))]
                newdef=[-dot(r,v)for r in D]
                newdef[-1]+=F(n,density(t))
                H.append(olddef)
                Hs.append(newdef+[dot(q[2],v)])
            if n<=8 and all(size(u)<=6 for u in t):
                coeff=[dot(r,v)for r in D]
                read0=[u-val(coeff,sum(A[i]))for i,u in enumerate(v)if i>=12]
                assert read0[-2]==0
                H8.append(read0[:5])
    assert seen==1205 and S.Matrix(V[:17]).rank()==8 and S.Matrix(V[:37]).rank()==11 and S.Matrix(V).rank()==12
    assert len(H)==28 and S.Matrix(H).rank()==2 and S.Matrix(Hs).rank()==2
    assert S.Matrix([r[:-1]for r in Hs]).rank()==1
    assert S.Matrix(H8).rank()==5
    assert any(fails)
    name,df=min(fails)
    print(label,"1205 exact order-ten conditions; strict next failures",len(fails))
    print(label,"first strict defect",name,df)
    print(label,"literal physical ranks 8/11/12; true safe seventh null q12; actual H8 offsite restricted rank 5")
    return name,df,len(fails)

if __name__=="__main__":
    assert check("graft",graft,phi_stage)==check("multisets",multi,phi_vec)
