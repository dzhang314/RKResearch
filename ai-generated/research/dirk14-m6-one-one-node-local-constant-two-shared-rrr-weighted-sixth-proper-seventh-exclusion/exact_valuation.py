#!/usr/bin/env python3
"""Universal projected norm valuations; exact sparse arithmetic using only stdlib."""
from fractions import Fraction as Q

nv=10                          # w, r, four q coefficients, four unknown missing coefficients
mzero=(0,)*nv
class P:
    def __init__(self,value=0):
        if isinstance(value,P):
            self.d=value.d
        elif isinstance(value,dict):
            self.d={m:Q(v) for m,v in value.items() if v}
        else:
            self.d={mzero:Q(value)} if value else {}
    def __add__(self,b):
        d=self.d.copy()
        for m,x in P(b).d.items():d[m]=d.get(m,0)+x
        return P(d)
    __radd__=__add__
    def __neg__(self):return P({m:-x for m,x in self.d.items()})
    def __sub__(self,b):return self+-P(b)
    def __rsub__(self,b):return P(b)+-self
    def __mul__(self,b):
        d={}
        for m,x in self.d.items():
            for n,y in P(b).d.items():
                k=tuple(a+b for a,b in zip(m,n))
                d[k]=d.get(k,0)+x*y
        return P(d)
    __rmul__=__mul__
    def __pow__(self,k):
        assert k>=0
        out=P(1)
        while k:
            if k%2:out=out*self
            self=self*self;k//=2
        return out
    def __bool__(self):return bool(self.d)
    def __eq__(self,b):return self.d==P(b).d
    def coeff(self,j,i=0):
        return P({m[:i]+(0,)+m[i+1:]:a for m,a in self.d.items() if m[i]==j})
    def divrem(self,b):
        a,r,d=self.d.copy(),{},{}
        LM=max(b.d);aa=b.d[LM]
        while a:
            m=max(a)
            t=tuple(x-y for x,y in zip(m,LM))
            if min(t)<0:r[m]=a.pop(m);continue
            q=a[m]/aa
            d[t]=q
            for n,y in b.d.items():
                k=tuple(x+y for x,y in zip(t,n))
                v=a.get(k,0)-q*y
                if v:a[k]=v
                else:a.pop(k,None)
        return P(d),P(r)
    def quo(self,b):
        a,r=self.divrem(b)
        assert not r
        return a
    def rem(self,b):return self.divrem(b)[1]
def var(i):return P({mzero[:i]+(1,)+mzero[i+1:]:1})

w,r=var(0),var(1)
q=tuple(var(j) for j in range(2,6))
la=tuple(var(j) for j in range(6,10))+(P(1),)
D=r*(r+1);G=-D;H=r*r-4*r+1;M=5*r*r-14*r+5;T=r*r-r+1
W0=r*r+8*r+1
Psi=w**4+(r+1)**2*Q(1,12)*(3*la[3]*w**3+2*T*la[2]*w**2
       +3*(r-1)**2*T*la[1]*w+(r-2)*(r-1)**2*(2*r-1)*W0*la[0])
A=(r-2)*sum(t*w**j*D**(3-j) for j,t in enumerate(q))
B=-(2*r-1)*sum(t*w**j*(r+1)**(3-j) for j,t in enumerate(q))
C=(r+1)*H*sum(t*(-w)**j*H**(3-j) for j,t in enumerate(q))
V=sum(la[j]*w**j*((2-r)*D**(4-j)-r*(2*r-1)*(r+1)**(4-j)).quo(r-1) for j in range(5))
h=q[3]*V
f=(A-B)*(H*M*(w*A-h)-G*(w*C-M*h))-H*(M*A-C)*(w*(A-r*B)+(r-1)*h)
D0=r*(r+1)**2*(r-1)*(r-2)*(r-Q(1,2))*H
b=f.quo((r-1)**2).rem(Psi).quo(D0)
assert max(m[0] for m in b.d)==3
assert max(m[1]+2*m[0] for m in b.d)==10
assert all(m[1]+2*m[0]<=8 for m in Psi.d)
assert all(x.denominator%202751 and x.denominator%202987 for z in (b,Psi,V) for x in z.d.values())
print("exact guard divisions and norm weighted-degree bound 40")
u=tuple(b.coeff(j) for j in range(4))
s=tuple(Psi.coeff(j) for j in range(5))
f=r+1
assert all(not t.rem(f**2) for t in s[:4]+u[:3])
print("r=-1: each of four scale roots pays valuation 3/2")
f=r-1
assert all(not t.rem(f**2) for t in s[:2]+u[:2])
assert s[2].rem(f)==Q(2,3)*la[2]
assert not (u[0].quo(f**2)*s[2]-s[0].quo(f**2)*u[2]).rem(f)
print("r=1: two collision roots each pay valuation 3")
for f in (r-2,2*r-1,W0):
    assert not s[0].rem(f) and not u[0].rem(f)
    # The coefficient λ1 times a ratio polynomial, proved relatively prime
    # to f by ordinary Euclid after extracting the λ1 coefficient.
    a,b0=s[1].coeff(1,7),f
    assert not any(any(m[j] for j in range(nv) if j!=1) for m in a.d)
    while b0:a,b0=b0,a.rem(b0)
    assert a and all(not any(m) for m in a.d)
print("r=2,1/2 and allowed zero-scale parameter: exact simple scale-zero factor")
