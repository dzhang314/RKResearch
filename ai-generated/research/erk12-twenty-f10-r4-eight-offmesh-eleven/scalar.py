"""Exact rational-centre, ball-derivative contraction for the off-mesh scalar gate."""
from flint import arb,arb_mat,fmpq,ctx
from pathlib import Path
import json
from math import prod
from fractions import Fraction
CTX_ORDER=(4,5,1,0)
GG=(-1,20,-120,300,-330,132)
FF=(1,-14,56,-84,42)

def ev(co,x):
    y=0
    for c in reversed(co):y=y*x+c
    return y
def divdiff(xs,vals):
    return sum(y/prod(x-z for j,z in enumerate(xs)if j!=i)for i,(x,y) in enumerate(zip(xs,vals,strict=True)))
def eq(v):
    c,e,u,*ys=v
    z=[ys[i]for i in CTX_ORDER];r,s,t,q=z
    a=r+s;b=r*s
    A=r+s+t;B=r*s+r*t+s*t;C=r*s*t
    # Integer primitives after common nonzero scalings = 12, 60, 60.
    p=lambda x:3*x**4-4*a*x**3+6*b*x**2
    yp=lambda x:12*x**5-15*a*x**4+20*b*x**3
    pn=lambda x:12*x**5-15*A*x**4+20*B*x**3-30*C*x**2
    vals=[(x-c)*ev(GG,x)*42+132*e*ev(FF,x) for x in ys]
    for g,d in ((p,3),(yp,3),(pn,4)):
        xx=z[:d]
        vals.append(divdiff(xx,[(x-u)*g(x)/ev(GG,x)for x in xx]))
    return vals

class Dual:
    __slots__=('a','b')
    n=9
    def __init__(self,a,b=None):
        self.a=arb(a);self.b=[arb(0)]*self.n if b is None else b
    def c(self,t):
        return t if isinstance(t,Dual) else Dual(t)
    def __add__(s,t):
        t=s.c(t);return Dual(s.a+t.a,[a+b for a,b in zip(s.b,t.b)])
    __radd__=__add__
    def __neg__(s):
        return Dual(-s.a,[-a for a in s.b])
    def __sub__(s,t):
        return s+-s.c(t)
    def __rsub__(s,t):
        return s.c(t)+-s
    def __mul__(s,t):
        t=s.c(t);return Dual(s.a*t.a,[a*t.a+s.a*b for a,b in zip(s.b,t.b)])
    __rmul__=__mul__
    def inv(s):
        assert not s.a.contains(0)
        q=1/s.a
        return Dual(q,[-b*q*q for b in s.b])
    def __truediv__(s,t):
        return s*s.c(t).inv()
    def __rtruediv__(s,t):
        return s.c(t)*s.inv()
    def __pow__(s,d):
        if d<0:return s.inv()**(-d)
        ans=Dual(1)
        for _ in range(d):ans*=s
        return ans

def qr(x):
    t=Fraction(x)
    return fmpq(t.numerator,t.denominator)

def certify(p='scalar_ticket.json'):
    ctx.prec=1500
    dat=json.loads(Path(p).read_text())
    C=list(map(qr,dat['center']))
    r=qr(dat['radius'])
    B=arb_mat([[arb(qr(z))for z in row]for row in dat['inverse']])
    boxes=[arb(x,r)for x in C]
    assert all(z.contains(x-r) and z.contains(x+r)for x,z in zip(C,boxes,strict=True))
    DD=[Dual(z,[arb(j==i)for j in range(9)])for i,z in enumerate(boxes)]
    A=arb_mat([y.b for y in eq(DD)])
    E=arb_mat([[arb(i==j)for j in range(9)]for i in range(9)])-B*A
    F0=B*arb_mat([[x]for x in eq([arb(z)for z in C])])
    assert all(abs(F0[i,0]) < r/100 for i in range(9))
    assert all(sum(abs(E[i,j])for j in range(9))<fmpq(1,100)for i in range(9))
    c,e,u,*ys=boxes
    assert 0<ys[0]<ys[1]<ys[2]<ys[3]<ys[4]<u<ys[5]<1
    assert e<0 and not (u-arb(fmpq(1,2))).contains(0)
    assert all(not ev(GG,x).contains(0)for x in ys)
    print('Strict common-root contraction, six distinct real nodes, genuine off-mesh u, all G5 guards.')
    return boxes

if __name__=='__main__':
    certify()
