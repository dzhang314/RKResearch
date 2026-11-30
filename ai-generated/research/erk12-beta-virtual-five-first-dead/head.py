"""Exact rational Fehlberg pair and the strict first-dead virtual B5 head."""
from functools import lru_cache
from itertools import combinations_with_replacement
from math import prod
import sympy as s

Q=s.Rational
H=s.QQ
z,o=H.zero,H.one
X=s.Symbol("X")

@lru_cache(None)
def size(t):return 1+sum(map(size,t))

@lru_cache(None)
def catalog(n):
    # Build a rooted tree by a multiset of smaller trees of total size n-1.
    layer={1:[()]}
    all0=[()]
    for k in range(2,n+1):
        arr=sorted(all0,key=lambda t:(size(t),t))
        def multisets(left, at):
            if left==0:
                yield ()
                return
            for i in range(at,len(arr)):
                t=arr[i];w=size(t)
                if w>left:break
                for tail in multisets(left-w,i):yield (t,)+tail
        layer[k]=list(multisets(k-1,0))
        all0+=layer[k]
    return all0

def basis(A,b,K):
    piv={}
    for j,(row,r) in enumerate(zip(A,b,strict=True)):
        v=list(row)+[r]
        for k in range(len(row)):
            if not v[k]:continue
            if k not in piv:
                d=v[k];piv[k]=[x/d for x in v];break
            t=v[k];v=[a-t*b if b else a for a,b in zip(v,piv[k],strict=True)]
        else:
            assert not v[-1],('incompatible literal equation',j)
    return piv

def solve(A,b,K):
    P=basis(A,b,K);ans=[K.zero]*len(A[0])
    for j,r in sorted(P.items(),reverse=True):
        ans[j]=r[-1]-sum((a*b for a,b in zip(r[j+1:-1],ans[j+1:],strict=True)),K.zero)
    assert all(sum((a*b for a,b in zip(row,ans,strict=True)),K.zero)==u for row,u in zip(A,b,strict=True))
    return ans

def ae(A,F,t,K):
    return sum((a*b for a,b in zip(A,F[t])),K.zero)

def tree(A,L,K):
    F={}
    for t in L:
        F[t]=[prod((size(v)*ae(row,F,v,K)for v in t),start=K.one)for row in A]
    return F

fe=[
 [Q(1,4)],[Q(3,32),Q(9,32)],
 [Q(1932,2197),-Q(7200,2197),Q(7296,2197)],
 [Q(439,216),-8,Q(3680,513),-Q(845,4104)],
 [-Q(8,27),2,-Q(3544,2565),Q(1859,4104),-Q(11,40)]
]
fe4=[Q(25,216),0,Q(1408,2565),Q(2197,4104),-Q(1,5),0]
fe5=[Q(16,135),0,Q(6656,12825),Q(28561,56430),-Q(9,50),Q(2,55)]

TT=catalog(5)
T4=[t for t in TT if size(t)<=4]
def data(scale=Q(11,20),x=Q(3,20)):
 e=H.convert(scale);x=H.convert(x)
 old=[[]]+fe
 LL=list(map(H.convert,fe4));BB=list(map(H.convert,fe5))
 A=[[e*H.convert(k)for k in row]for row in old]
 B=[e*k for k in BB]
 L=[e*k for k in LL]
 A+= [[l+t*(b-l)for l,b in zip(L,B,strict=True)]+[z]*i
                for i,t in enumerate((0,-1,2,3))]
 F=tree(A,TT,H)
 p=lambda t,u:u**size(t)/size(t)
 assert all(ae(B,F,t,H)==p(t,e)for t in TT)
 assert all(ae(L,F,t,H)==p(t,e)for t in T4)
 A.append(solve([F[t]for t in T4],[p(t,x)for t in T4],H))
 F=tree(A,TT,H)
 y=x+x*(x-e)/(2*(2*x-e))
 assert y not in (0,e,x)
 A.append(solve([F[t]for t in TT],[p(t,y)for t in TT],H))
 F=tree(A,TT,H)
 assert len(basis([F[t]for t in TT],[z]*len(TT),H))==9
 return A,F,B,L,e,x,y
