"""Pure rational interval arithmetic for the root-inclusion replay."""
from fractions import Fraction as F
# Outward quantization never changes the exact containment argument;
# it keeps the rational replay bounded even at many high-degree evaluations.
GRID=1<<1024
class I:
    def __init__(self,a=0,b=None):
        a=F(a); b=a if b is None else F(b)
        assert a<=b
        self.a=F((a.numerator*GRID)//a.denominator,GRID)
        self.b=F(-((-b.numerator*GRID)//b.denominator),GRID)
    def __add__(self,r):
        r=r if isinstance(r,I) else I(r)
        return I(self.a+r.a,self.b+r.b)
    __radd__=__add__
    def __neg__(self): return I(-self.b,-self.a)
    def __sub__(self,r): return self+-r
    def __rsub__(self,r): return (-self)+r
    def __mul__(self,r):
        r=r if isinstance(r,I) else I(r)
        lo,hi=self.a,self.b
        a,b=r.a,r.b
        w=(lo*a,lo*b,hi*a,hi*b)
        return I(min(w),max(w))
    __rmul__=__mul__
    def __truediv__(self,r):
        r=r if isinstance(r,I) else I(r)
        assert not r.zero()
        return self*I(1/r.b,1/r.a)
    def __rtruediv__(self,r): return I(r)/self
    def __pow__(self,p):
        if p<0: return (I(1)/self)**(-p)
        r=I(1); x=self
        while p:
            if p%2:r=r*x
            p//=2
            if p:x=x*x
        return r
    def zero(self): return self.a<=0<=self.b
    def absmax(self): return max(abs(self.a),abs(self.b))
    def absmin(self): return 0 if self.zero() else min(abs(self.a),abs(self.b))

def center(a,r):
    a,r=F(a),F(r)
    return I(a-r,a+r)

def at(vals,x):
    v=0
    for c in vals[::-1]:v=v*x+c
    return v

def zpoint(vals,x,y):
    # x,y exact rational center coordinates, coeffs real intervals.
    rx,ry=I(0),I(0)
    for c in vals[::-1]:
        rx,ry=rx*x-ry*y+c,rx*y+ry*x
    return rx,ry

def certify_roots(co,centers,rad):
    assert len(centers)==len(co)-1 and not co[-1].zero()
    rr=[(F(x),F(y)) for x,y in centers]; r=F(rad)
    for i,(x,y) in enumerate(rr):
        assert y==0 or abs(y)>r
        for a,b in rr[:i]:
            assert (a-x)**2+(b-y)**2>4*r*r
    d1=[i*c for i,c in enumerate(co) if i]
    d2=[i*c.absmax() for i,c in enumerate(d1) if i]
    for a,b in rr:
        xx,yy=zpoint(co,a,b)
        dx,dy=zpoint(d1,a,b)
        upper=xx.absmax()+yy.absmax()
        lower=max(dx.absmin(),dy.absmin())
        B2=at(d2,I(abs(a)+abs(b)+r)).b
        # On the circle |delta|=r the constant and second/higher terms
        # are strictly smaller than the linear term for every allowed P.
        assert upper+r*r*B2/2<r*lower,(float(a),float(b))
