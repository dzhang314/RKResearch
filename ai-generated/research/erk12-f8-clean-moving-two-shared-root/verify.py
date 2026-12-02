"""Outward exact real isolated first-shared-t certificate."""
from fractions import Fraction
from functools import reduce
from math import prod
from flint import arb,fmpq,ctx
ctx.prec=620
def rq(x,d=1):
    a=Fraction(x)/Fraction(d)
    return fmpq(a.numerator,a.denominator)
def aQ(x,d=1):return arb(rq(x,d))
class D:
    def __init__(self,x,d=None):
        self.x=x if isinstance(x,arb) else aQ(x)
        self.d=d if d is not None else (arb(0),)*5
    @staticmethod
    def co(y):return y if isinstance(y,D) else D(y)
    def __add__(self,y):
        y=self.co(y)
        return D(self.x+y.x,tuple(a+b for a,b in zip(self.d,y.d)))
    __radd__=__add__
    def __neg__(self):return D(-self.x,tuple(-a for a in self.d))
    def __sub__(self,y):return self+-self.co(y)
    def __rsub__(self,y):return self.co(y)+-self
    def __mul__(self,y):
        y=self.co(y)
        return D(self.x*y.x,tuple(a*y.x+self.x*b for a,b in zip(self.d,y.d)))
    __rmul__=__mul__
    def __truediv__(self,y):
        y=self.co(y)
        assert 0 not in y.x
        x=self.x/y.x
        return D(x,tuple((a-x*b)/y.x for a,b in zip(self.d,y.d)))
    def __rtruediv__(self,y):return self.co(y)/self
    def __pow__(self,k):
        assert isinstance(k,int) and k>=0
        return D(1) if k==0 else D(self.x**k,tuple(k*self.x**(k-1)*a for a in self.d))

def dQ(x,d=1):return D(aQ(x,d))

from json import loads
from pathlib import Path
from kernel import use4

cert = loads(Path(__file__).with_name("box.json").read_text())
center = cert["center"]
C = [[aQ(x) for x in row] for row in cert["inverse"]]
rad = rq(1,10**90)
box = [arb(rq(x),rad) for x in center]
FX = use4([D(x,tuple(arb(int(i==j)) for j in range(5))) for i,x in enumerate(box)],dQ)
FC = use4([D(aQ(x)) for x in center],dQ)
JF = [[sum(w*f.d[j] for w,f in zip(row,FX)) for j in range(5)] for row in C]
assert all(abs(sum(w*f.x for w,f in zip(row,FC))) < aQ("1e-111") for row in C)
assert all(sum(abs(w-int(i==j)) for j,w in enumerate(row)) < aQ("1e-34") for i,row in enumerate(JF))
print("actual original first-t pair and normalized next gate: unique 5D root, radius 1e-90, outward center <1e-111 and contraction <1e-34")
rr,Q4,coords,ds,ps,shape,cf,star,phi,g_r,rawproj,T0,T1,G0,G1 = use4(box,aQ,True)

def ev(f,x):
    z=arb(0)
    for w in reversed(f): z=z*x+w
    return z

def sharp(l,h):
    v0,v1=ev(Q4,aQ(l)),ev(Q4,aQ(h))
    assert (v0>0>v1) or (v1>0>v0)
    return arb((rq(l)+rq(h))/2,(rq(h)-rq(l))/2)

free=[sharp(*a) for a in cert["brackets"]]
o,z=aQ(1),aQ(0)
s,u,e,tp,rp=box
tau,t,g,k,beta,Ts,Tu=shape
r=rp*tau
assert free[0].contains(rp) and all(not x.overlaps(rp) for x in free[1:])
assert not Q4[-1].contains(0)
assert min(coords[:3])<0 and tp<0 and rp>0
physical_order=[coords[1],tp,coords[0],coords[2],z,*free,o]
assert all(a+aQ(".0175")<b for a,b in zip(physical_order,physical_order[1:]))
allx=coords+free
def poly(xs):
    h=[o]
    for x in xs:
        f=[z]*(len(h)+1)
        for j,c in enumerate(h):
            f[j]-=x*c
            f[j+1]+=c
        h=f
    return h
def J(f,x=o):
    return x*ev([c/(i+1) for i,c in enumerate(f)],x)
mass=[]
for j,x in enumerate(allx):
    f=poly(y for i,y in enumerate(allx) if i!=j)
    b=J(f)/ev(f,x)
    assert abs(b)>aQ(".0299") and abs(b)<aQ("2.04")
    mass.append(b)
assert any(b<0 for b in mass) and any(b>0 for b in mass)
assert all(0 not in v for v in (*ds,g,k,beta,Ts,Tu,star,tau,*cf,g_r))
assert abs(g_r/70-J(poly(y for j,y in enumerate(allx) if j!=6)))<aQ('1e-48')
print("all ten signed physical cardinal masses |b|>.0299, guarded original clocks separated >.0175; actual r is the first quartic root")
