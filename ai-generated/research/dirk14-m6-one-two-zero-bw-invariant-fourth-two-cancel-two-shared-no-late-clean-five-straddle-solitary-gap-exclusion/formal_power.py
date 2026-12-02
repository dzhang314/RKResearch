#!/usr/bin/env python3
"""The two exact projective roots, including the second family's first jet."""
from math import prod
from sympy import QQ
from sympy.polys.fields import field
from sys import argv
assert argv[1:] in ([],["direct"])
direct=bool(argv[1:])
K,b,c,r=field("b,c,r",QQ)
a=K(1)
ts=(a,b,c,r)

class Dual:
    def __init__(self,x,y=0):
        self.x,self.y=K(x),K(y)
    @staticmethod
    def of(x):return x if isinstance(x,Dual) else Dual(x)
    def __bool__(self):return bool(self.x or self.y)
    def __eq__(self,b):
        q=Dual.of(b)
        return self.x==q.x and self.y==q.y
    def __add__(self,b):
        q=Dual.of(b)
        return Dual(self.x+q.x,self.y+q.y)
    __radd__=__add__
    def __neg__(self):return Dual(-self.x,-self.y)
    def __sub__(self,b):return self+-Dual.of(b)
    def __rsub__(self,b):return Dual.of(b)+-self
    def __mul__(self,b):
        q=Dual.of(b)
        return Dual(self.x*q.x,self.x*q.y+self.y*q.x)
    __rmul__=__mul__
    def __truediv__(self,b):
        q=Dual.of(b)
        assert q.x
        x=self.x/q.x
        return Dual(x,(self.y-x*q.y)/q.x)

def row(ts,rhs):
    if not direct:
        out=[]
        for t in ts:
            u=[K(1)]
            for s in ts:
                if t==s:continue
                u=[(u[i-1] if i else 0)-s*(u[i] if i<len(u) else 0) for i in range(len(u)+1)]
            div=t*prod(t-s for s in ts if t!=s)
            out.append(sum(x*(v/div) for x,v in zip(rhs,u)))
        return tuple(out)
    n=len(ts)
    A=[[t**k for t in ts] for k in range(1,n+1)]
    B=list(rhs)
    for j in range(n):
        i=next(i for i in range(j,n) if A[i][j])
        A[i],A[j],B[i],B[j]=A[j],A[i],B[j],B[i]
        q=A[j][j]
        A[j]=[w/q for w in A[j]]
        B[j]=B[j]/q
        for i in range(n):
            if i==j:continue
            q=A[i][j]
            A[i]=[v-q*w for v,w in zip(A[i],A[j])]
            B[i]=B[i]-B[j]*q
    assert A==[[K(int(i==j)) for j in range(n)] for i in range(n)]
    return tuple(B)

def ip(nodes,vs,t):
    return sum(v*prod((t-s)/(u-s) for s in nodes if s!=u) for u,v in zip(nodes,vs))
def two_polynomials(mode):
    e=Dual(0,1) if mode==2 else Dual(0)
    alpha=Dual(a/6)-e/a
    D=(lambda t:Dual(a*a*t/6)) if mode==1 else (lambda t:alpha*(t*t)+e*t)
    ds=tuple(D(t) for t in ts)
    assert D(a)==a**3/6
    if mode==2:assert D(b)==Dual(a*b*b/6,b-b*b/a) and D(b).y
    T=[]
    for i,t in enumerate(ts):
        t0=t*t/2
        rhs=(Dual(t0),)
        if i>=1:rhs+=(D(t)+t**3/3,)
        if i>=2:rhs+=(D(t)*ip(ts[:2],L4,t)+t**4/4,)
        if i>=3:rhs+=(D(t)*ip(ts[:3],L5,t)+t**5/5,)
        T.append(row(ts[:i+1],rhs))
        if i==1:
            L4=tuple((sum(q*u**3 for q,u in zip(row_,ts))-t**4/4)/D(t) for row_,t in zip(T,ts))
        if i==2:
            L5=tuple((sum(q*u**4 for q,u in zip(row_,ts))-t**5/5)/D(t) for row_,t in zip(T,ts))
    def normalized(k,i):
        return sum(w*d*u**k for w,d,u in zip(T[i],ds,ts))/ds[i]
    hs=tuple(normalized(0,i) for i in range(2))
    ks=tuple(normalized(1,i) for i in range(3))
    for i,t in enumerate(ts):
        h=ip(ts[:2],hs,t)
        k=ip(ts[:3],ks,t)
        assert h==normalized(0,i) and k==normalized(1,i)
        if mode==1:
            assert h==t/2 and k==t*t/3+a*a/6
        else:
            assert h==alpha+t/3+e/(alpha*6)
            assert k==alpha*ip(ts[:2],L4,t)+e+t*t/4+(e*t)/(alpha*12)

two_polynomials(1)
two_polynomials(2)
print("formal fixed cubic families pay all three opening equations; quadratic family pays the exact first jet")
