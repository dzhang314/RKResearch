#!/usr/bin/env python3
from fractions import Fraction as F
from itertools import permutations
from math import prod
import sys
direct=sys.argv[1]=='direct'
rel=[F(i) for i in ([5,-6,4] if direct else [1,-2,-2])]
class K:
    def __init__(self,a=0):
        if isinstance(a,K): self.a=a.a
        elif isinstance(a,(list,tuple)): self.a=tuple(F(v) for v in list(a)+[0]*(3-len(a)))
        else: self.a=(F(a),F(0),F(0))
    def __bool__(self):return any(self.a)
    def __eq__(self,b):return self.a==K(b).a
    def __add__(self,b):
        if isinstance(b,P):return NotImplemented
        return K([a+b for a,b in zip(self.a,K(b).a)])
    __radd__=__add__
    def __neg__(self):return K([-a for a in self.a])
    def __sub__(self,b):
        if isinstance(b,P):return NotImplemented
        return self+-K(b)
    def __rsub__(self,b):return K(b)+-self
    def __mul__(self,b):
        if isinstance(b,P):return NotImplemented
        c=[F(0)]*5
        bs=K(b).a
        for i,a in enumerate(self.a):
            for j,bj in enumerate(bs):c[i+j]+=a*bj
        for l in (4,3):
            for j,a in enumerate(rel): c[l-3+j]+=a*c[l]
        return K(c[:3])
    __rmul__=__mul__
    def __truediv__(self,b):
        b=K(b)
        cols=[(b*K([i==j for i in range(3)])).a for j in range(3)]
        M=[[cols[j][i] for j in range(3)]+[self.a[i]] for i in range(3)]
        for j in range(3):
            i=next(i for i in range(j,3) if M[i][j])
            M[i],M[j]=M[j],M[i]
            a=M[j][j]
            M[j]=[v/a for v in M[j]]
            for i in range(3):
                if i!=j:
                    a=M[i][j]
                    M[i]=[u-a*v for u,v in zip(M[i],M[j])]
        ans=K([r[-1] for r in M])
        assert ans*b==self
        return ans
    def __rtruediv__(self,b):return K(b)/self
    def __pow__(self,n):
        out=K(1)
        for _ in range(n):out=out*self
        return out

class P:
    def __init__(self,a=None):
        self.a=[K(v) for v in (a if isinstance(a,list) else ([] if a is None else [a]))]
        while self.a and not self.a[-1]:self.a.pop()
    @staticmethod
    def C(x):return x if isinstance(x,P) else P(x)
    def __bool__(self):return bool(self.a)
    def __eq__(self,b):return self.a==self.C(b).a
    def __getitem__(self,i):return self.a[i] if i<len(self.a) else K()
    def __add__(self,b):
        b=self.C(b);return P([self[i]+b[i] for i in range(max(len(self.a),len(b.a)))])
    __radd__=__add__
    def __neg__(self):return P([-a for a in self.a])
    def __sub__(self,b):return self+-self.C(b)
    def __rsub__(self,b):return self.C(b)+-self
    def __mul__(self,b):
        b=self.C(b)
        if not self.a or not b.a:return P()
        c=[K() for _ in range(len(self.a)+len(b.a)-1)]
        for i,a in enumerate(self.a):
            for j,w in enumerate(b.a):c[i+j]=c[i+j]+a*w
        return P(c)
    __rmul__=__mul__
    def __truediv__(self,b):return P([v/b for v in self.a])
    def __pow__(self,n):
        p=P(1)
        for _ in range(n):p=p*self
        return p
    def at(self,x):
        p=K()
        for a in self.a[::-1]:p=p*x+a
        return p
    def I(self):return P([0]+[a/(j+1) for j,a in enumerate(self.a)])
    def qexact(self,b):
        p,q=self,P()
        while p and len(p.a)>=len(b.a):
            h=P([0]*(len(p.a)-len(b.a))+[p.a[-1]/b.a[-1]])
            p=p-h*b
            q=q+h
        assert not p
        return q
def res(A,B):
    m,n=len(A.a)-1,len(B.a)-1
    T=[[K()]*i+A.a[::-1]+[K()]*(n-1-i) for i in range(n)]
    T += [[K()]*i+B.a[::-1]+[K()]*(m-1-i) for i in range(m)]
    N=m+n
    if direct:
        ans=K()
        for s in permutations(range(N)):
            vals=[T[i][s[i]] for i in range(N)]
            if all(vals):
                ans+=(-1)**sum(s[i]>s[j] for i in range(N) for j in range(i+1,N))*prod(vals)
        return ans
    ans=K(1)
    for j in range(N):
        i=next((i for i in range(j,N) if T[i][j]),None)
        if i is None:return K()
        if i!=j:
            T[i],T[j]=T[j],T[i]
            ans=-ans
        p=T[j][j]
        ans=ans*p
        for i in range(j+1,N):
            if not T[i][j]:continue
            s=T[i][j]/p
            for k in range(j+1,N):T[i][k]=T[i][k]-s*T[j][k]
    return ans

x=K([0,1]) if direct else K([2,1])
assert x**3-4*x*x+6*x-5==0
X=P([0,1]);q=x*x-4*x+1
y=-x*(x+1)/q
k=6*(x-1)**2/(5*(x-2)*(2*x-1))
assert y==(2*x*x-x+5)/5
assert k*x-x*(x+1)/(5*(x-2)*(2*x-1))==y
if direct:
    J3=P([0,0,x/2,-(1+x)/3,F(1,4)])
    g=1+x+y; h=x+y+x*y; l=x*y
    J4=P([0,0,-l/2,h/3,-g/4,F(1,5)])
    J4x=P([0,0,0,-l/3,h/4,-g/5,F(1,6)])
else:
    p3=X*(X-1)*(X-x)
    p4=(X-y)*p3
    J3,J4,J4x=p3.I(),p4.I(),(X*p4).I()
E=J3.at(1)
V=J3.at(y)/E
Kx=J4x.at(x)/E
assert V==(-306*x*x+917*x-585)/625
assert Kx==(431*x*x-669*x+745)/575
W=J4.qexact(X-x)/(E*k)
W2=W.qexact(X*X)
psi1=J4x.at(1)/E
psiy=J4x.at(y)/(E*V)
B0=psi1*(X-x)*(X-y)/((1-x)*(1-y))+psiy*(X-1)*(X-x)/((y-1)*(y-x))
N=(J4x/E-W*B0).qexact((X-1)*(X-y))*((x-1)*(x-y))
N2=N.qexact(X*X)
assert W2==((x*x-5*x+7)*X**2+(-x*x+7*x-15)*X-2*x+10)/2
assert N2==-((1441*x*x-2801*x+3255)*X**2+(-6133*x*x+10989*x-14295)*X+6992*x*x-11868*x+15640)/1150
assert res(W2,N2)==(39482*x*x-149618*x+120890)/330625
H=1+(X-1)*(1/V-1)/(y-1)
A=N2-Kx*W2*H.at(x)
B=1-X*X*W2*H
assert len(A.a)==3 and A[2]==(-9033*x*x+46301*x-66755)/73600
assert len(B.a)==6 and B[5]==(238861*x*x-664689*x+458671)/160000
assert res(A,B)==(190594992626791*x*x-204760260767123*x+340117324815565)/60293120000000000
print('Pure raw14 effective carrier ratio: exact two quadratics and guarded independent numerator/denominator.')
print('Two guarded characteristic-zero resultants and exact highest marked-scale coefficient; at most 87 tuples per a*.')
