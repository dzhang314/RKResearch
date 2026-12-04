#!/usr/bin/env python3
"""Exact low-degree moment closure for a clean functional on a formal clock."""
from fractions import Fraction as F
from itertools import permutations
from math import comb
from sys import argv
mode=argv[1]
assert mode in ("fast","direct")

class P:
    def __init__(self,c=0):
        if isinstance(c,P): c=c.c
        elif not isinstance(c,dict): c={(0,0):F(c)}
        self.c={ij:F(x) for ij,x in c.items() if x}
    def __add__(self,b):
        z=self.c.copy()
        for ij,y in P(b).c.items():z[ij]=z.get(ij,0)+y
        return P(z)
    __radd__=__add__
    def __neg__(self):return P({ij:-x for ij,x in self.c.items()})
    def __sub__(self,b):return self+-P(b)
    def __rsub__(self,b):return P(b)+-self
    def __mul__(self,b):
        z={}
        for (i,j),x in self.c.items():
            for (k,l),y in P(b).c.items():
                z[i+k,j+l]=z.get((i+k,j+l),0)+x*y
        return P(z)
    __rmul__=__mul__
    def __truediv__(self,b):return self*(1/F(b))
    def __pow__(self,n):
        assert n>=0
        v=P(1)
        for _ in range(n):v=v*self
        return v
    def __eq__(self,b):return self.c==P(b).c
    def deg(self,j):return max((ij[j] for ij in self.c),default=-1)
    def ev(self,a,b):return sum(x*a**i*b**j for (i,j),x in self.c.items())
    def coeff(self,j):return P({(i,0):x for (i,k),x in self.c.items() if k==j})
    def el(self,a):return P({(j,0):sum(x*a**i for (i,k),x in self.c.items() if k==j)
                            for j in range(self.deg(1)+1)})
    def atparam(self,a):return self.el(a)
    def trim(self):return [self.c.get((i,0),F(0)) for i in range(self.deg(0)+1)]

p=P({(1,0):1})
w=P({(0,1):1})
def mul(a,b):
    z=[P() for _ in range(len(a)+len(b)-1)]
    for i,c in enumerate(a):
        for j,d in enumerate(b):z[i+j]=z[i+j]+c*d
    return z

def moment(q,z,j):
    return sum(c*z**i*(F(1,i+j+3)-F(1,i+j+2)) for i,c in enumerate(q))

def homog(q,n,d,j,order):
    return sum(c*n**i*d**(order-i)*(F(1,i+j+3)-F(1,i+j+2)) for i,c in enumerate(q))

def uv_divrem(a,b):
    assert b.deg(1)<1 and b.deg(0)>=0
    q=P();d=b.deg(0);bc=b.c[d,0]
    while a.deg(0)>=d:
        i=a.deg(0)-d;v=a.c[i+d,0]/bc
        sc=v*p**i
        q=q+sc;a=a-sc*b
    return q,a

def uv_gcd(*args):
    t=P()
    for a in args:
        while len(a.c):t,a=a,uv_divrem(t,a)[1]
    return t/t.c[t.deg(0),0] if t.c else t

def numerical_det(rows):
    n=len(rows);a=[list(r) for r in rows];d=F(1)
    for i in range(n):
        j=next((j for j in range(i,n) if a[j][i]),None)
        if j is None:return 0
        if j!=i:a[j],a[i]=a[i],a[j];d=-d
        lead=a[i][i];d*=lead
        for j in range(i+1,n):
            z=a[j][i]/lead
            for k in range(i+1,n):a[j][k]-=z*a[i][k]
    return d

def resultant(f,g):
    m,n=f.deg(1),g.deg(1)
    assert min(m,n)>=0
    f=tuple(f.coeff(i) for i in range(m,-1,-1))
    g=tuple(g.coeff(i) for i in range(n,-1,-1))
    o=P()
    M=[(o,)*i+f+(o,)*(n-1-i) for i in range(n)]
    M+=[(o,)*i+g+(o,)*(m-1-i) for i in range(m)]
    if mode=="fast":
        d=n*max(c.deg(0) for c in f)+m*max(c.deg(0) for c in g)
        x0=-d//2
        a=[numerical_det([[c.ev(h,0) for c in row] for row in M]) for h in range(x0,x0+d+1)]
        Ptot=P();stem=P(1)
        for i in range(d+1):
            Ptot=Ptot+a[0]*stem
            stem=stem*(p-x0-i)/(i+1)
            a=[y-x for x,y in zip(a,a[1:])]
        return Ptot
    ans=P()
    for perm in permutations(range(m+n)):
        z=P(1)
        for i,j in enumerate(perm):
            z=z*M[i][j]
            if not z.c:break
        if z.c:
            o=(-1)**sum(perm[i]>perm[j] for i in range(m+n) for j in range(i+1,m+n))
            ans=ans+o*z
    return ans

# Carrier fourth, p=k, w=r, and the first exterior trio has the pure third law.
d=6*p-1
q=mul([-p,d],[p,-1,1])
e0,e1=[a*moment(q,w,j) for j,a in enumerate((60,420))]
quart=[35,-555,3237,-8297,8064]
Q=sum(c*p**i for i,c in enumerate(quart))
assert resultant(e0,e1)==10*p**4*d*(36*p-7)*Q
assert uv_gcd(e0.el(F(7,36)),e1.el(F(7,36)))==p-F(7,6)
assert all((-1)**i*c>0 for i,c in enumerate(quart))
if mode=="fast":
    seq=[Q,sum(i*c*p**(i-1) for i,c in enumerate(quart) if i)]
    while seq[-1].deg(0)>0:
        rem=-uv_divrem(seq[-2],seq[-1])[1]
        assert rem.c
        seq.append(rem/abs(rem.c[rem.deg(0),0]))
    def variations(x):
        a=[v.ev(x,0) for v in seq]
        assert all(a)
        return sum(x*y<0 for x,y in zip(a,a[1:]))
    assert len(seq)==5 and variations(0)==variations(F(1,4))==2 and Q.ev(0,0)>0
else:
    for i in range(64):
        a,b=F(i,256),F(1,256)
        c=[sum(v*comb(n,j)*a**(n-j)*b**j for n,v in enumerate(quart) if n>=j)
           for j in range(5)]
        assert all(sum(c[j]*F(comb(i,j),comb(4,j)) for j in range(i+1))>0 for i in range(5))
print("Fourth carrier: two signed moment equations leave only the forbidden old label 7/6.")

# Carrier third, p=k, w=u and r=k/(6k-1).
q=mul([-w,1],[p,-1,1])
e0,e1=[a*homog(q,p,d,j,3) for j,a in enumerate((60,420))]
ratio3=lambda k,r,u: -r*r/240+r*u/144+k*(r/144-u/72)+k*(r*r/80-r*u/48)
M=lambda r,s,u: F(1,20)*(-r*r)+r*(s+u)/12-s*u/6
# Check the ratio identity by a full coefficient-degree grid. In (s,r,u),
# degree bounds are (7,2,1); k=s(1-s) and t=1-s are already substituted.
for s in range(-3,5):
    t=1-s;k=s*t
    Bs=F(-1,12)*s**3*(2*t-s);Bt=F(-1,12)*t**3*(2*s-t)
    for r in (F(-1),F(1,3),F(2)):
        for u in (F(0),F(5,2)):
            assert t*Bs*M(r,t,u)-s*Bt*M(r,s,u)==s*t*(s-t)*ratio3(k,r,u)
e2=-(450*p*p*w-39*p*p-165*p*w+8*p+15*w)*p
assert e2 == 720*(-p*p/240+p*d*w/144+p*(p*d/144-d*d*w/72)+p*(p*p/80-p*d*w/48))
res=[resultant(a,b) for a,b in ((e0,e1),(e0,e2),(e1,e2))]
common=p**3*(5*p-1)*(6*p-1)*(36*p-7)
assert uv_gcd(*res)==common/common.c[common.deg(0),0]
assert uv_gcd(*(e.el(F(1,5)) for e in (e0,e1,e2)))==1
assert uv_gcd(*(e.el(F(7,36)) for e in (e0,e1,e2)))==p-F(7,6)
print("Third carrier: the exterior ratio removes the residual quadratic, and both remaining fibres are forbidden.")

# Carrier first/second: p=r, s=1-r, t=k/d, w=u.
r=p;s=1-r;k=r*s;d=6*k-1
q=mul(mul([-s,1],[-k,d]),[-w,1])
e0,e1=[a*moment(q,r,j) for j,a in enumerate((60,420))]
Bs=-(s**4/4-s**3/3+k*s*s/2)
d4Bt=-(k**4/4-k**3*d/3+k**3*d*d/2)
dMy=moment(mul([-k,d],[-w,1]),r,0)
Ms=moment(mul([-s,1],[-w,1]),r,0)
e2=k*d*d*Bs*dMy-s*d4Bt*Ms
res=[resultant(a,b) for a,b in ((e0,e1),(e0,e2),(e1,e2))]
g=uv_gcd(*res)
assert g.c and g==p**g.deg(0)
print("First-two carrier: all pairwise eliminants have only the forbidden zero-clock gcd.")

# Extra independent return after the delayed pure rational curve.
x=p;q=x*x-4*x+1;y=-x*(x+1)
A=x**4-11*x**3+38*x*x-43*x+3;u=-(4*x**4-18*x**3+12*x*x+24*x-10)
hull=mul(mul([-1,1],[-y,q]),[-u,A])
a,b=(moment(hull,x,j) for j in range(2))
g=uv_gcd(a,b)
assert g.c and g==x**g.deg(0)
print("Delayed independent return: the two anchored moments exclude a second independent return, even with an extra unit.")
