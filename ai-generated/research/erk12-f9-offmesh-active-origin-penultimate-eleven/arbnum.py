"""Minimal outward scalar ring: every division requires a uniformly live divisor."""
from fractions import Fraction
from flint import arb,fmpq,ctx

ctx.prec=600
def cv(x):
    if isinstance(x,Ball):return x.v
    if isinstance(x,Fraction):return arb(fmpq(x.numerator,x.denominator))
    return arb(x)

class Ball:
    __slots__=('v',)
    def __init__(self,x=0):
        self.v=cv(x)
    def __add__(x,y):return Ball(x.v+cv(y))
    __radd__=__add__
    def __neg__(x):return Ball(-x.v)
    def __sub__(x,y):return Ball(x.v-cv(y))
    def __rsub__(x,y):return Ball(cv(y)-x.v)
    def __mul__(x,y):return Ball(x.v*cv(y))
    __rmul__=__mul__
    def __truediv__(x,y):
        y=cv(y)
        assert 0 not in y
        z=x.v/y
        assert z.is_finite()
        return Ball(z)
    def __rtruediv__(x,y):return Ball(y)/x
    def __pow__(x,n):
        assert isinstance(n,int) and n>=0
        # Explicit repeated multiplication: Arb's general exponent
        # interface can return indeterminate for balls crossing zero.
        y=arb(1)
        for _ in range(n):y=y*x.v
        return Ball(y)
    def __bool__(x):return 0 not in x.v
    def __eq__(x,y):
        return 0 in (x.v-cv(y))
    def __lt__(x,y):return x.v<cv(y)
    def __gt__(x,y):return x.v>cv(y)
    def __abs__(x):return Ball(abs(x.v))
    def __repr__(x):return str(x.v)
    def sqrt(x):
        assert x.v>0
        return Ball(x.v.sqrt())
    def __float__(x):return float(x.v)
