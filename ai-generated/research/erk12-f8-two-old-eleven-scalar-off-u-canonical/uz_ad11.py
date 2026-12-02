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
        self.d=d if d is not None else (arb(0),)*11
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

def sqrt(h):
    h=D.co(h)
    assert h.x>0
    x=h.x.sqrt()
    return D(x,tuple(v/(2*x)for v in h.d))
