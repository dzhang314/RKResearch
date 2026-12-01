#!/usr/bin/env python3
"""Universal rational-polynomial identities, in exact Fraction arithmetic."""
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

r=R((0,1)); H=r*r-4*r+1; D=r*r-r+1; M=5*r*r-14*r+5
z=-r*(1+r)/H
Y=lambda x:x**3/4-(1+r)*x*x/3+r*x/2
xs=(R(1),r,z)
ys=[Y(x) for x in xs]
assert ys==[(2*r-1)/12,-r*r*(r-2)/12,-r*r*(r-2)*(r+1)*(2*r-1)*M/(12*H**3)]
alpha=-(1+r+z);gamma=r+(1+r)*z;delta=-r*z
A0=-delta/4;A1=r/2-gamma/4;A2=-(1+r)/3-alpha/4
assert (12*H*A0,12*H*A1,12*H*A2)==(-3*r*r*(r+1),6*r*D,-(r+1)*D)
assert A1*A1-4*A0*A2==r*r*(r-2)*(2*r-1)*D/(12*H**2)
v=[1/y for y in ys]
L=(z-1)*(v[1]-v[0])-(r-1)*(v[2]-v[0])
assert L==36*(r-1)**5*D/(r*r*(r+1)*H*M)
W=[R(0),R(0),R(0)]
for i,t in enumerate(xs):
    a,b=(w for j,w in enumerate(xs) if j!=i)
    rho=v[i]/((t-a)*(t-b))
    W=[u+rho*w for u,w in zip(W,(a*b,-a-b,1))]
assert all(a+b*t+c*t*t==vi for t,vi in zip(xs,v) for a,b,c in (W,))
assert W[2]==-36*(r-1)**2*H*D/(r**3*(r-2)*(r+1)*(2*r-1)*M)
S=alpha-W[1]/W[2]
N=W[0]/W[2]-gamma+S*alpha
assert delta-S*gamma+N*alpha==-4*r**3*(r+1)/((r-1)**2*D)
print("universal exact discriminant, reciprocal-affine and reciprocal h2 identities verified over Q(r)")
