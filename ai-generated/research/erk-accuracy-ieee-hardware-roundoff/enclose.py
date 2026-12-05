"""Outward interval audit of selected high-precision reference maps, and integer RN.

The interval engine uses genuine directed MPFR endpoint arithmetic; no
probabilistic roundoff model is involved. Infinite exponent range sufficient
for these normal-sized reference computations.
"""
from common import *
P=192
DOWN=G.context(precision=P,round=G.RoundDown)
UP=G.context(precision=P,round=G.RoundUp)
class I:
    __slots__=('lo','hi')
    def __init__(self,x,hi=None):
        if isinstance(x,I):
            self.lo,self.hi=x.lo,x.hi
        elif hi is not None:self.lo,self.hi=x,hi
        else:
            q=Q(x)
            with DOWN:self.lo=G.mpfr(q)
            with UP:self.hi=G.mpfr(q)
    def __neg__(self):
        with DOWN:l=-self.hi
        with UP:h=-self.lo
        return I(l,h)
    def __add__(self,b):
        b=I(b)if not isinstance(b,I)else b
        with DOWN:l=self.lo+b.lo
        with UP:h=self.hi+b.hi
        return I(l,h)
    __radd__=__add__
    def __sub__(self,b):return self+-I(b)
    def __rsub__(self,b):return I(b)+-self
    def __mul__(self,b):
        b=I(b)if not isinstance(b,I)else b
        a=self
        with DOWN:l=min(a.lo*b.lo,a.lo*b.hi,a.hi*b.lo,a.hi*b.hi)
        with UP:h=max(a.lo*b.lo,a.lo*b.hi,a.hi*b.lo,a.hi*b.hi)
        return I(l,h)
    __rmul__=__mul__
    def __truediv__(self,b):
        b=I(b)if not isinstance(b,I)else b
        assert b.lo*b.hi>0
        a=self
        with DOWN:l=min(a.lo/b.lo,a.lo/b.hi,a.hi/b.lo,a.hi/b.hi)
        with UP:h=max(a.lo/b.lo,a.lo/b.hi,a.hi/b.lo,a.hi/b.hi)
        return I(l,h)
    def __eq__(self,b):
        b=I(b)if not isinstance(b,I)else b
        return self.lo==self.hi==b.lo==b.hi

def audit(T,p,t,y,h,R):
    V=casttab(T,I);r=step(V,p,I(t),tuple(map(I,y)),I(h),consts=I)
    r=list(r[0])+list(r[1]);s=list(R[0])+list(R[1]);
    widths=[]
    with G.context(precision=384):
        for a,b in zip(r,s):
            assert a.lo<=a.hi
            # A high-precision rounded centre can lie a tiny <2^-300
            # distance outside an exact point interval due to its own rounding.
            gap=max(a.lo-b,b-a.hi,0);scale=max(abs(a.lo),abs(a.hi),G.mpfr(1))
            assert gap<=scale*G.exp2(-300),(gap,scale,a.lo,a.hi,b)
            widths.append(float(a.hi-a.lo))
    return max(widths,default=0.)

class RN:
    """Independent rational -> binary ties-even kernel, no MPFR arithmetic."""
    __slots__=('q','fmt')
    def __init__(self,x,fmt):
        self.fmt=fmt;self.q=format_bits_q(Q(x),fmt)
    @classmethod
    def already(cls,x,fmt):
        a=object.__new__(cls);a.fmt=fmt;a.q=Q(x);return a
    def _c(self,x):return x.q if isinstance(x,RN)else Q(x)
    def __add__(self,x):return RN(self.q+self._c(x),self.fmt)
    __radd__=__add__
    def __neg__(self):return RN.already(-self.q,self.fmt)
    def __sub__(self,x):return RN(self.q-self._c(x),self.fmt)
    def __rsub__(self,x):return RN(self._c(x)-self.q,self.fmt)
    def __mul__(self,x):return RN(self.q*self._c(x),self.fmt)
    __rmul__=__mul__
    def __truediv__(self,x):return RN(self.q/self._c(x),self.fmt)
    def __eq__(self,x):return self.q==self._c(x)
    def bits(self):return bits_exact(self.q,self.fmt)
def fused_rn(a,b,c):return RN(a.q*b.q+c.q,a.fmt)

def round_audit(T,p,t,y,h,fmt,policy,observed):
    conv=lambda x:RN.already(x,fmt)
    V=casttab(T,conv)
    e=step(V,p,conv(t),tuple(map(conv,y)),conv(h),policy,
           zero=conv(0),fma=fused_rn,consts=conv)
    expected=[v.bits()for L in e for v in L]
    assert all(samebits(a,b,fmt)for a,b in zip(expected,observed)),(expected,observed)
    return sum(a!=b for a,b in zip(expected,observed))
