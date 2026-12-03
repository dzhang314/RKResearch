"""Outward rational-preconditioned contraction for the x-common F11 low fibre."""
from pathlib import Path
import json
from fractions import Fraction as Q
from flint import arb, arb_mat, fmpq, ctx
from eqs import values

class Jet:
    __slots__=("x","d")
    def __init__(self,x,d=None):
        self.x=arb(x);self.d=list(d)if d is not None else [arb(0)]*3
    @staticmethod
    def __co(x):
        return x if isinstance(x,Jet)else Jet(x)
    def __add__(self,y):
        y=self.__co(y)
        return Jet(self.x+y.x,[a+b for a,b in zip(self.d,y.d)])
    __radd__=__add__
    def __neg__(self):return Jet(-self.x,[-a for a in self.d])
    def __sub__(self,y):return self+-self.__co(y)
    def __rsub__(self,y):return self.__co(y)+-self
    def __mul__(self,y):
        y=self.__co(y)
        return Jet(self.x*y.x,[a*y.x+b*self.x for a,b in zip(self.d,y.d)])
    __rmul__=__mul__
    def __truediv__(self,y):
        y=self.__co(y);assert 0 not in y.x
        t=self.x/y.x
        return Jet(t,[(a-t*b)/y.x for a,b in zip(self.d,y.d)])
    def __rtruediv__(self,y):return self.__co(y)/self
    def __pow__(self,j):
        assert j>=0
        if not j:return Jet(1)
        return Jet(self.x**j,[j*self.x**(j-1)*a for a in self.d])
def a(x):
    v=Q(x);return arb(fmpq(v.numerator,v.denominator))
def bound(x,y,emit=False):
    X=[a(v)for v in json.loads(Path(__file__).with_name("center.json").read_text())]
    E=[ [arb(i==j)for j in range(3)] for i in range(3)]
    box=[arb(X[i],a("1e-99"))for i in range(3)]
    def calc(coords):
        J=[Jet(v,e)for v,e in zip(coords,E)]
        g,p=values(*J,Jet(x),Jet(y),Jet(1))
        return g,p
    ge,_=calc(X)
    d=arb_mat([g.d for g in ge]); inv=d.inv()
    M=arb_mat([[inv[i,j].mid()for j in range(3)]for i in range(3)])
    q=arb_mat([[g.x]for g in ge]);mq=M*q
    move=max(abs(mq[i,0]).upper()for i in range(3))
    g,p=calc(box)
    G=arb_mat(E)-M*arb_mat([v.d for v in g])
    qt=max(sum(abs(G[i,j]).upper()for j in range(3))for i in range(3))
    assert move<a("1e-128") and qt<a("1e-80")
    assert all(abs(x.x).lower()>a("1e-7")for x in p)
    if emit:print("fixed rational preconditioner; radius 1e-99, center move",move.str(6),"contraction",qt.str(6))
    return box
