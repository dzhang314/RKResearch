#!/usr/bin/env python3
from fractions import Fraction as F
from itertools import permutations
from math import prod
import sys

direct=sys.argv[1]=='direct'
trace=F(3)
class K:
    def __init__(self,a=0,b=0):
        if isinstance(a,K):self.a,self.b=a.a,a.b
        else:self.a,self.b=F(a),F(b)
    def __bool__(self):return bool(self.a or self.b)
    def __eq__(self,o):o=K(o);return (self.a,self.b)==(o.a,o.b)
    def __add__(self,o):
        if isinstance(o,P):return NotImplemented
        o=K(o);return K(self.a+o.a,self.b+o.b)
    __radd__=__add__
    def __neg__(self):return K(-self.a,-self.b)
    def __sub__(self,o):
        if isinstance(o,P):return NotImplemented
        return self+-K(o)
    def __rsub__(self,o):return K(o)+-self
    def __mul__(self,o):
        if isinstance(o,P):return NotImplemented
        o=K(o);return K(self.a*o.a-self.b*o.b,self.a*o.b+self.b*o.a+trace*self.b*o.b)
    __rmul__=__mul__
    def __truediv__(self,o):
        o=K(o);c=K(o.a+trace*o.b,-o.b);n=o*c
        assert n.b==0 and n.a!=0
        return self*c*K(1/n.a)
    def __rtruediv__(self,o):return K(o)/self
    def __pow__(self,n):
        q=K(1)
        for _ in range(n):q=q*self
        return q
cvt=F
class P:
    def __init__(self,v=None):
        self.v=list(map(cvt,([] if v is None else (v if isinstance(v,list) else [v]))))
        while self.v and not self.v[-1]:self.v.pop()
    @staticmethod
    def C(o):return o if isinstance(o,P) else P(o)
    def __bool__(self):return bool(self.v)
    def __eq__(self,o):return self.v==self.C(o).v
    def __getitem__(self,i):return self.v[i] if i<len(self.v) else cvt(0)
    def __add__(self,o):
        o=self.C(o)
        return P([self[i]+o[i] for i in range(max(len(self.v),len(o.v)))])
    __radd__=__add__
    def __neg__(self):return P([-a for a in self.v])
    def __sub__(self,o):return self+-self.C(o)
    def __rsub__(self,o):return self.C(o)+-self
    def __mul__(self,o):
        o=self.C(o)
        if not self.v or not o.v:return P()
        c=[cvt(0)]*(len(self.v)+len(o.v)-1)
        for i,a in enumerate(self.v):
            for j,b in enumerate(o.v):c[i+j]=c[i+j]+a*b
        return P(c)
    __rmul__=__mul__
    def __truediv__(self,o):return P([a/o for a in self.v])
    def __pow__(self,n):
        p=P(1)
        for _ in range(n):p=p*self
        return p
    def at(self,z):
        v=cvt(0)
        for a in reversed(self.v):v=v*z+a
        return v
    def qr(self,b):
        p,q=self,P()
        while p and len(p.v)>=len(b.v):
            s=P([0]*(len(p.v)-len(b.v))+[p.v[-1]/b.v[-1]])
            p=p-s*b
            q=q+s
        return q,p
def res(A,B):
    m,n=len(A.v)-1,len(B.v)-1
    N=m+n
    T=[[cvt(0)]*i+A.v[::-1]+[cvt(0)]*(n-1-i) for i in range(n)]
    T += [[cvt(0)]*i+B.v[::-1]+[cvt(0)]*(m-1-i) for i in range(m)]
    if direct:
        s=cvt(0)
        for q in permutations(range(N)):
            vals=[T[i][q[i]] for i in range(N)]
            if all(vals):s+=(-1)**sum(q[i]>q[j] for i in range(N) for j in range(i+1,N))*prod(vals)
        return s
    ans=cvt(1)
    for j in range(N):
        i=next((i for i in range(j,N) if T[i][j]),None)
        if i is None:return cvt(0)
        if i!=j:T[i],T[j]=T[j],T[i];ans=-ans
        a=T[j][j];ans=ans*a
        for i in range(j+1,N):
            if not T[i][j]:continue
            s=T[i][j]/a
            for k in range(j+1,N):T[i][k]=T[i][k]-s*T[j][k]
    return ans

def jac(x,Aidx):
    q=x*x-4*x+1
    y=-x*(x+1)/q
    u=P([0,1])
    z=[cvt(1),x,y,u]
    rat=[cvt(1),x**3*(2-x)/(2*x-1),x**3*(x-2)*(x+1)**2*(5*x*x-14*x+5)/q**4,None]
    A=P.C(z[Aidx])
    ids=[i for i in range(4) if i!=Aidx]
    a,b,c=[z[i] for i in ids]
    S,T,U=a+b+c,a*b+a*c+b*c,a*b*c
    m=[A**i/((i+2)*(i+3)) for i in range(5)]
    momP=m[3]-S*m[2]+T*m[1]-U*m[0]
    momQ=m[4]-S*m[3]+T*m[2]-U*m[1]
    def I(i):
        (s,t)=[z[j] for j in ids if j!=i]
        return m[2]-(s+t)*m[1]+s*t*m[0]
    i,j=ids[:2]
    L=I(i)*rat[i]/z[i]-I(j)*rat[j]/z[j]
    return momP,momQ,L,y
def cleared(x,case):
    q=x*x-4*x+1
    P0,Q0,L,y=jac(x,case)
    if case==0:
        return P0*(60*q),Q0*(420*q),L*(60*(2*x-1)*q**3/(x*x*(x-2)**2*(x-1)))
    if case==2:
        return P0*(60*q**3),Q0*(420*q**4),L*(60*(2*x-1)*q*q/(x*(x-1)*(x+1)))
    assert not Q0[0]
    return P0*(60*q),P(Q0.v[1:])*(420*q),L*(60*(2*x-1)*q/(x-1))

R0=[-2,16,-53,115,-178,171,-77]
S0=[-1,7,-14,3,13]
R3=[35,-275,887,-1714,2242,-1714,887,-275,35]
S3=[13,-62,93,-62,13]
n=0
for x in map(F,range(3,28)):
    q=x*x-4*x+1;h1=x*x-3*x+1;h2=7*x*x-22*x+7
    for k in (0,2,3):
        A,B,L=cleared(x,k)
        assert [len(v.v)-1 for v in (A,B,L)]==([1,1,1] if k<3 else [3,3,2])
        if k==0:
            R=P(R0).at(x);S=3*q*P(S0).at(x)
        elif k==2:
            R=-x**4*(x+1)**2*q*h1*h2*(11*x**4-62*x**3+106*x*x-62*x+11)
            S=3*x**3*(x+1)*q*h1*h2
        else:
            R=10*x**4*(x+1)*q*h2*P(R3).at(x)
            S=50*x**6*(x+1)**2*q*h2*P(S3).at(x)
        assert (res(A,B),res(A,L))==(R,S)
        n+=1

for a,b in ((R0,S0),(R3,S3)):
    if direct:
        a,b=P(a),P(b)
        while b:a,b=b,a.qr(b)[1]
        assert len(a.v)==1
    else:
        p=101
        assert a[-1]%p and b[-1]%p
        a=[r%p for r in a];b=[r%p for r in b]
        while b:
            while a and len(a)>=len(b):
                m=len(a)-len(b);v=a[-1]*pow(b[-1],-1,p)%p
                for i,w in enumerate(b):a[m+i]=(a[m+i]-v*w)%p
                while a and a[-1]==0:a.pop()
            a,b=b,a
        assert len(a)==1 and a[0]!=0

cvt=K
x=K(0,1)
trace=F(3)
P0,Q0,L,y=jac(x,2)
assert L==x/12 
trace=F(22,7)
P0,Q0,L,y=jac(x,2)
U=P([0,1])
assert P0==-(6*U*x-29*x+7)/360
assert y==7*(x+1)/6 and P0== -x*(U-y)/60
P0,Q0,L=cleared(x,3)
y=7*(x+1)/6
A,r=P0.qr(U-y);B,s=Q0.qr(U-y)
assert not r and not s and len(A.v)==len(B.v)==3
assert res(A,B)==(15014976480-41797166400*x)/40353607!=0
print(f'{n} degree-bounded exact Jacobi/third-obstruction resultant checks; both coprimalities and irreducible quadratic fibres verified.')
