"""Rational-center and outward first-derivative replay; no root finder in proof."""
from pathlib import Path
from fractions import Fraction
import json
from flint import arb, ctx, fmpq as Rat, fmpq_mat
from kernel import *

ctx.prec=1250
DIM=7
zero=arb(0)
one=arb(1)

def qrat(n,d=1):
    x=Fraction(n)/d
    return Rat(x.numerator,x.denominator)

def aQ(n,d=1):
    return arb(qrat(n,d))

class AD:
    def __init__(self,x,d=None):
        self.value=x if isinstance(x,arb) else aQ(x)
        self.d=(zero,)*DIM if d is None else tuple(d)

    @staticmethod
    def co(x):
        return x if isinstance(x,AD) else AD(x)

    def __add__(self,y):
        y=self.co(y)
        return AD(self.value+y.value,(a+b for a,b in zip(self.d,y.d)))

    __radd__=__add__

    def __neg__(self):
        return AD(-self.value,(-a for a in self.d))

    def __sub__(self,y):
        return self+-self.co(y)

    def __rsub__(self,y):
        return self.co(y)+-self

    def __mul__(self,y):
        y=self.co(y)
        return AD(self.value*y.value,(a*y.value+self.value*b for a,b in zip(self.d,y.d)))

    __rmul__=__mul__

    def __truediv__(self,y):
        y=self.co(y)
        assert 0 not in y.value
        c=self.value/y.value
        return AD(c,((a-c*b)/y.value for a,b in zip(self.d,y.d)))

    def __rtruediv__(self,y):
        return self.co(y)/self

    def __pow__(self,n):
        assert isinstance(n,int) and n>=0
        return AD(1) if n==0 else AD(self.value**n,(a*n*self.value**(n-1) for a in self.d))

def dQ(n,d=1):
    return AD(aQ(n,d))

def val(a):
    return a.value if isinstance(a,AD) else a

def guard(x):
    assert 0 not in val(x),x

def audit(x,cut="1e-100"):
    x=val(x)
    assert 0 in x and abs(x)<aQ(cut),x

def box(a,r):
    return arb(a,r)

def cut_int(l,h):
    return box((l+h)/2,(h-l)/2)

def contract():
    spec=json.loads(Path(__file__).with_name('centers.json').read_text())
    indices=spec['indices']
    c=list(map(aQ,spec['center']))
    rad=aQ(spec['radius'])
    I=[[one if j==k else zero for j in range(DIM)] for k in range(DIM)]

    def run(X):
        Z=[AD(x,d) for x,d in zip(X,I)]
        P=list(map(dQ,spec['fixed']))
        for i,x in zip(indices,Z[4:]):
            P[i]=x
        return equations(Z[:4],P,dQ,audit,guard)

    f0,_=run(c)
    fb,bag=run([box(v,rad) for v in c])
    J=fmpq_mat([[a.mid().fmpq() for a in f.d] for f in f0])
    # R is defined by exact inversion of a specific rational matrix.
    Ri=J.inv()
    Ri=[[arb(Ri[i,j]) for j in range(DIM)] for i in range(DIM)]
    e=max(abs(dot(row,[f.value for f in f0],zero)) for row in Ri)
    slopes=[sum((abs(I[i][j]-dot(row,[f.d[j] for f in fb],zero))
                for j in range(DIM)),zero) for i,row in enumerate(Ri)]
    assert e<rad/4 and all(q<aQ('1e-70') for q in slopes)
    print('7 original exact equations: rational contraction, inverse Jacobian verified, bounds <1e-260 and <1e-70')
    assert e<aQ('1e-260')
    assert all(0 in f.value for f in fb)
    def only(x):
        return [only(a) for a in x] if isinstance(x,list) else val(x)
    K={k:only(v) for k,v in bag.items()}
    W=K['W']
    tail=[]
    for j in spec['remaining_lo']:
        d=10**spec['remaining_digits']
        l,h=aQ(int(j),d),aQ(int(j)+1,d)
        assert ev(W,l,zero)*ev(W,h,zero)<0
        ty=cut_int(l,h)
        assert 0 not in ev([i*a for i,a in enumerate(W)][1:],ty,zero)
        tail.append(ty)
    assert 0 not in ev([i*a for i,a in enumerate(W)][1:],K['t1'],zero)
    T=K['T']+[K['t1']]+tail
    assert all(abs(x-y)>aQ('.013') for x,y in combinations([zero,one]+T,2))
    print('exact real cubic: prescribed first receiver plus two disjoint IVT roots; all 12 physical scalar gaps >.013')
    K['T']=T
    return K

if __name__=='__main__':
    contract()
