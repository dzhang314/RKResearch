#!/usr/bin/env python3
"""Exact rational-function proof of the three complete third-row squares."""
from fractions import Fraction as F
from sys import argv
assert argv[1:] in ([],['direct'])
direct=bool(argv[1:])

def trim(xs):
    xs=list(map(F,xs))
    while xs and not xs[-1]:xs.pop()
    return tuple(xs)
def add(x,y):
    return trim((x[i] if i<len(x) else 0)+(y[i] if i<len(y) else 0)
                for i in range(max(len(x),len(y))))
def sc(x,c):return trim(t*c for t in x)
def mul(x,y):
    if not x or not y:return ()
    a=[F(0)]*(len(x)+len(y)-1)
    for i,t in enumerate(x):
        for j,u in enumerate(y):a[i+j]+=t*u
    return trim(a)
def divrem(x,y):
    assert y
    out=[F(0)]*max(0,len(x)-len(y)+1)
    while x and len(x)>=len(y):
        d=len(x)-len(y); c=x[-1]/y[-1]
        out[d]=c
        x=add(x,(F(0),)*d+sc(y,-c))
    return trim(out),x
def gcd(x,y):
    while y:x,y=y,divrem(x,y)[1]
    return sc(x,1/x[-1]) if x else ()
class K:
    def __init__(self,n=0,d=(1,)):
        if isinstance(n,K):self.n,self.d=n.n,n.d;return
        if isinstance(n,(int,F)):n=(n,)
        n,d=trim(n),trim(d)
        assert d
        if not n:self.n,self.d=(),(F(1),);return
        g=gcd(n,d)
        q,r=divrem(n,g); w,s=divrem(d,g)
        assert not r and not s
        self.n,self.d=sc(q,1/w[-1]),sc(w,1/w[-1])
    def __add__(self,y):
        y=K(y);return K(add(mul(self.n,y.d),mul(y.n,self.d)),mul(self.d,y.d))
    __radd__=__add__
    def __neg__(self):return K(sc(self.n,-1),self.d)
    def __sub__(self,y):return self+-K(y)
    def __rsub__(self,y):return K(y)+-self
    def __mul__(self,y):
        y=K(y);return K(mul(self.n,y.n),mul(self.d,y.d))
    __rmul__=__mul__
    def __truediv__(self,y):
        y=K(y);return K(mul(self.n,y.d),mul(self.d,y.n))
    def __rtruediv__(self,y):return K(y)/self
    def __pow__(self,j):
        a=K(1)
        for _ in range(j):a=a*self
        return a
    def __bool__(self):return bool(self.n)
    def __eq__(self,y):
        y=K(y);return (self.n,self.d)==(y.n,y.d)

def row(T,Y):
    if not direct:
        ans=[]
        for t in T:
            u,v=(u for u in T if u!=t)
            ans.append((u*v*Y[0]-(u+v)*Y[1]+Y[2])/(t*(t-u)*(t-v)))
        return tuple(ans)
    A=[[t**i for t in T]+[Y[i-1]] for i in range(1,4)]
    for i in range(3):
        j=next(j for j in range(i,3) if A[j][i])
        A[i],A[j]=A[j],A[i]
        q=A[i][i]
        A[i]=[t/q for t in A[i]]
        for j in range(3):
            if j==i:continue
            q=A[j][i]
            A[j]=[x-q*y for x,y in zip(A[j],A[i])]
    assert tuple(tuple(A[i][j] for j in range(3)) for i in range(3))==tuple(
        tuple(K(int(i==j)) for j in range(3)) for i in range(3))
    return tuple(v[-1] for v in A)

def measured(p,q,r,U,V):
    e=p**3/6
    T=(q**3/6-U)/(p*(q-p))
    delta=q/2-(p/q)*T
    L=U*3*p/2+(U*(q-p/2)+q**3*(q-2*p)/12)*(r-p)/(q-p)
    H=U*p/2+(U*(delta-p/2)+e*T)*(r-p)/(q-p)
    Rhs=(U*r*r/2,U*(r**3/3+V),U*r**4/4+V*L)
    taps=row((p,q,r),Rhs)
    assert all(sum(t**k*w for t,w in zip((p,q,r),taps))==Rhs[k-1] for k in (1,2,3))
    return sum(d*t for d,t in zip((e,U,V),taps))-V*H

a=K((0,1)); z=K(1); b=(5*a-3)/(5*(2*a-1)); p=10*a*a-12*a+3
ratio=b*(1-2*b)/(a*(1-2*a))
Dbfix=(a**3/6)*ratio
f=lambda t:t*(10*t*t-12*t+3)/6
assert ratio*f(a)==f(b) and Dbfix==a*a*f(b)/p
assert 3-5*(a+b)+10*a*b==0
# The cleared measured polynomial has degree <=3 in the ratio variable.
# Checking these four fixed probes in Q(a) proves full coefficient equality.
p1=10*a*a-10*a+3
for X in map(K,(0,1,-1,2)):
    s=(6*p*X-a*a)**2
    v0=-X*(5*a-3)*p1*(-a*p+6*X)**2/(9000*a*a*(a-1)**2*(2*a-1)**4*(5*a-2))
    v1=-(5*a-3)*p1*s/(54000*(a-1)**2*(2*a-1)**4*(5*a-2))
    v2=(5*a-3)*s/(10800*(a-1)*(2*a-1)**3*(5*a-2))
    assert measured(z,a,b,X,ratio*X)==v0
    assert measured(a,z,b,X,Dbfix)==v1
    assert measured(a,b,z,Dbfix,X)==v2
print('Three exact third-row scalar/signed squares over Q(a)[X], four complete probes each.')
