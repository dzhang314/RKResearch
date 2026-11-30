"""Exact rational functions via FLINT multivariate polynomial gcd."""
from flint import fmpq, fmpq_mpoly, fmpq_mpoly_ctx
ctx=fmpq_mpoly_ctx.get(("r","u","w"),"lex")
one=ctx.constant(1)
zero=ctx.constant(0)

def quo(a,b):
    if b.is_one():return a
    if a.is_zero():return zero
    q,r=divmod(a,b)
    assert r.is_zero()
    return q

class Fr:
    __slots__=("n","d")
    def __init__(self,n,d=one,reduce=False):
        assert not d.is_zero()
        if n.is_zero():
            self.n,self.d=zero,one
            return
        if reduce and not d.is_one():
            g=n.gcd(d); n,d=quo(n,g),quo(d,g)
        lc=d.leading_coefficient()
        if lc!=1:
            n,d=n*(1/lc),d*(1/lc)
        self.n,self.d=n,d
    def __bool__(self):return not self.n.is_zero()
    def __add__(self,x):
        q=cvt(x)
        if q is None:return NotImplemented
        if not q:return self
        if not self:return q
        if self.d==q.d:return Fr(self.n+q.n,self.d,True)
        g=self.d.gcd(q.d)
        a,b=quo(self.d,g),quo(q.d,g)
        n=self.n*b+q.n*a
        if n.is_zero():return Fr(zero)
        d=a*q.d
        if g.is_one():return Fr(n,d)
        h=n.gcd(g)
        return Fr(quo(n,h),quo(d,h))
    __radd__=__add__
    def __neg__(self):return Fr(-self.n,self.d)
    def __sub__(self,x):
        q=cvt(x)
        if q is None:return NotImplemented
        return self+-q
    def __rsub__(self,x):
        q=cvt(x)
        if q is None:return NotImplemented
        return q+-self
    def __mul__(self,x):
        q=cvt(x)
        if q is None:return NotImplemented
        if not self or not q:return Fr(zero)
        g=self.n.gcd(q.d)
        h=q.n.gcd(self.d)
        return Fr(quo(self.n,g)*quo(q.n,h),quo(self.d,h)*quo(q.d,g))
    __rmul__=__mul__
    def __truediv__(self,x):
        q=cvt(x)
        if q is None:return NotImplemented
        return self*Fr(q.d,q.n)
    def __rtruediv__(self,x):
        q=cvt(x)
        if q is None:return NotImplemented
        return q/self
    def __eq__(self,x):
        q=cvt(x)
        if q is None:return NotImplemented
        return self.n==q.n and self.d==q.d
    def __pow__(self,i):
        if i<0:return Fr(self.d,self.n)**(-i)
        return Fr(self.n**i,self.d**i)
    def at(self,*args):
        den=self.d(*args)
        assert den
        return self.n(*args)/den

def K(x):
    if isinstance(x,Fr):return x
    if isinstance(x,fmpq_mpoly):return Fr(x)
    if isinstance(x,(int,fmpq)):return Fr(ctx.constant(x))
    raise ValueError("unsupported rational-function datum")
def cvt(x):
    try:return K(x)
    except ValueError:return None
r,u,w=map(K,ctx.gens())
