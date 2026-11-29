"""Exact rational interval selection for the real algebraic evaluation."""
from fractions import Fraction as Q
from math import isqrt
class I:
    __slots__=('lo','hi')
    def __init__(self,l=0,r=None):
        if isinstance(l,I): self.lo,self.hi=l.lo,l.hi;return
        self.lo=Q(l);self.hi=Q(l if r is None else r);assert self.lo<=self.hi
    def __add__(a,b):b=I(b);return I(a.lo+b.lo,a.hi+b.hi)
    __radd__=__add__
    def __neg__(a):return I(-a.hi,-a.lo)
    def __sub__(a,b):return a+-I(b)
    def __rsub__(a,b):return I(b)+-a
    def __mul__(a,b):
        b=I(b); t=[x*y for x in (a.lo,a.hi)for y in (b.lo,b.hi)];return I(min(t),max(t))
    __rmul__=__mul__
    def inv(a):
        assert a.lo>0 or a.hi<0
        return I(1/a.hi,1/a.lo)
    def __truediv__(a,b):return a*I(b).inv()
    def __rtruediv__(a,b):return I(b)*a.inv()
    def __pow__(a,n):
        if n<0:return a.inv()**(-n)
        if n==0:return I(1)
        b=a**(n//2);return b*b*a if n%2 else b*b
    def sqrt(a):
        assert a.lo>0
        D=2**320
        def ix(f):return isqrt((f.numerator*D*D)//f.denominator)
        return I(Q(ix(a.lo),D),Q(ix(a.hi)+1,D))
    def sign(a):return 1 if a.lo>0 else -1 if a.hi<0 else 0
    def __repr__(a):return f'[{float(a.lo):.15g}, {float(a.hi):.15g}]'
PFX='52393576689567345477809458474543221614514244939614654251976445165271358770602000'
LB=Q(int(PFX),10**len(PFX)); UB=LB+Q(1,10**len(PFX))
def val(poly,v):
    ans=I()
    for c in reversed(poly.coeffs()):ans=ans*v+Q(str(c))
    return ans
def orient(P,t,sq):
    w=I(LB,UB)
    assert val(P,I(LB)).sign()*val(P,I(UB)).sign()==-1
    assert val(P.derivative(),w).sign()
    ti=val(t,w);si=val(sq,w).sqrt()
    assert 0<si.lo<si.hi<w.lo<w.hi<ti.lo<ti.hi<1
    print('real root uniquely bracketed; oriented positive s,v,t:',si,w,ti,flush=True)
    return w,si,ti
def spec_interval(x,v,s):return val(x.a,v)+val(x.b,v)*s
if __name__=='__main__':
    from identity8 import h
    from specialize8 import reduce_mesh
    orient(*reduce_mesh(h))
