#!/usr/bin/env python3
"""Exact pure-fifth clock-cofactor coefficients in stdlib Q(r)[x]."""
from pathlib import Path
from ast import literal_eval
from fractions import Fraction as F

def P(xs):
    out=list(map(F,xs))
    while out and out[-1]==0:out.pop()
    return tuple(out)
def add(u,v,sign=1):
    return P((u[i] if i<len(u) else 0)+sign*(v[i] if i<len(v) else 0) for i in range(max(len(u),len(v))))
def mul(u,v):
    if not u or not v:return ()
    out=[F(0)]*(len(u)+len(v)-1)
    for i,a in enumerate(u):
        for j,b in enumerate(v):out[i+j]+=a*b
    return P(out)
def div(u,v):
    assert v
    rem=list(u);q=[F(0)]*max(0,len(u)-len(v)+1)
    while len(rem)>=len(v):
        j=len(rem)-len(v);a=rem[-1]/v[-1];q[j]=a
        for i,b in enumerate(v):rem[i+j]-=a*b
        while rem and rem[-1]==0:rem.pop()
    return P(q),P(rem)
def gcd(u,v):
    while v:u,v=v,div(u,v)[1]
    return P(x/u[-1] for x in u)
class R:
    def __init__(self,n,d=(1,)):
        if isinstance(n,R):
            self.n,self.d=n.n,n.d
            return
        n=P(n if isinstance(n,(tuple,list)) else (n,))
        d=P(d);assert d
        if not n:self.n,self.d=(),(F(1),);return
        g=gcd(n,d)
        n,r=div(n,g);assert not r
        d,r=div(d,g);assert not r
        cs=d[-1]
        self.n,self.d=P(x/cs for x in n),P(x/cs for x in d)
    def __add__(self,v):
        v=R(v);return R(add(mul(self.n,v.d),mul(v.n,self.d)),mul(self.d,v.d))
    __radd__=__add__
    def __neg__(self):return R(P(-x for x in self.n),self.d)
    def __sub__(self,v):return self+-R(v)
    def __rsub__(self,v):return R(v)+-self
    def __mul__(self,v):
        v=R(v);return R(mul(self.n,v.n),mul(self.d,v.d))
    __rmul__=__mul__
    def __truediv__(self,v):
        v=R(v);return R(mul(self.n,v.d),mul(self.d,v.n))
    def __rtruediv__(self,v):return R(v)/self
    def __pow__(self,n):
        t=R(1)
        for _ in range(n):t=t*self
        return t
    def __eq__(self,v):
        v=R(v);return mul(self.n,v.d)==mul(v.n,self.d)


# The inner rational-function arithmetic above follows the project's
# universal-weighted-prefix replay; the outer clock polynomials are new.
def poly(co):
    out=[R(v) for v in co]
    while out and out[-1]==0:out.pop()
    return tuple(out)
def plus(a,b,sign=1):
    return poly((a[i] if i<len(a) else R(0))+sign*(b[i] if i<len(b) else R(0))
                for i in range(max(len(a),len(b))))
def scale(a,c):return poly(v*c for v in a)
def times(a,b):
    c=()
    for i,v in enumerate(a):c=plus(c,poly((R(0),)*i+scale(b,v)))
    return c
def ev(a,x):
    h=R(0)
    for v in reversed(a):h=h*x+v
    return h
def integ(a):return poly((R(0),)+tuple(v/(i+1) for i,v in enumerate(a)))
def product(labels):
    out=poly((1,))
    for t in labels:out=times(out,poly((-t,1)))
    return out
def interp(xs,ys):
    c=list(ys)
    for i in range(1,len(xs)):
        for j in range(len(xs)-1,i-1,-1):
            c[j]=(c[j]-c[j-1])/(xs[j]-xs[j-i])
    t=()
    for x,y in reversed(tuple(zip(xs,c))):t=plus(times(t,poly((-x,1))),poly((y,)))
    assert all(ev(t,x)==y for x,y in zip(xs,ys))
    return t
def quotient(a,b):
    assert b and b[-1]==1
    q=()
    while len(a)>=len(b):
        t=poly((R(0),)*(len(a)-len(b))+(a[-1],))
        q=plus(q,t);a=plus(a,times(t,b),-1)
    assert not a
    return q

r=R((0,1));one=R(1);zero=R(0)
H=r*r-4*r+1;G=-r*(r+1);M0=5*r*r-14*r+5
z=G/H;old=(r,one,z)
x=poly((0,1));h3=product(old)
p3=times(x,product(old[:2]));p4=times(x,h3)
phi=integ(p3);xp3=integ(times(x,p3))
ph=tuple(ev(phi,t) for t in old)
assert ph[0]==r**3*(2-r)/12 and ph[1]==(2*r-1)/12
assert ph[2]/ph[0]==-(r+1)**2*(2*r-1)*M0/H**4
ell=interp(old[:2],[ev(xp3,t)/v for t,v in zip(old[:2],ph[:2])])
assert ev(xp3,z)==ev(ell,z)*ph[2]
l=plus(ell,poly((-z,)))
g=integ(p4);h=integ(times(x,p4))
assert all(ev(g,t)==v*ev(l,t) for t,v in zip(old,ph))
A2=interp(old,[ev(h,t)/v for t,v in zip(old,ph)])
Q=quotient(plus(plus(A2,times(x,l),-1),
                times(poly((ev(A2,zero),-ev(l,zero))),scale(h3,1/ev(h3,zero))),-1),x)
x2=poly((0,0,1));x3=poly((0,0,0,1))
U=quotient(plus(h,times(x,g),-1),x3)
e0=plus(times(p4,integ(phi)),times(phi,g),-1)
e1=plus(plus(scale(times(p4,plus(x,ell,-1)),-1),g),times(phi,l))
e2=scale(l,-1)
q2=times(Q,Q); u=times(x2,U)
N=plus(plus(times(e0,q2),times(times(e1,u),Q)),times(e2,times(u,u)))
F5=quotient(N,times(x3,times(h3,h3)))
C=literal_eval(Path(__file__).with_name("coefficients.txt").read_text())
den=6000*r**2*(r-2)**2*(2*r-1)**2*H*M0**2
assert [len(a)-1 for a in C]==[12,12,12,12,11,11]
assert len(F5)==len(C)==6 and all(t*den==R(a) for t,a in zip(F5,C))
print("exact standard-library Q(r)[x] clock quintic and cleared coefficients verified")
