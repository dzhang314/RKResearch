"""Exact polynomial quotient arithmetic over the rationals."""
from flint import fmpq_poly
from mesh import Q
def quotient(M):
    class K:
        __slots__=('v',)
        def __init__(self,x=0,y=1):
            self.v=x.v if isinstance(x,K) else x%M if isinstance(x,fmpq_poly) else fmpq_poly([Q(x,y)])
        def __add__(self,b):return K(self.v+K(b).v)
        __radd__=__add__
        def __neg__(self):return K(-self.v)
        def __sub__(self,b):return self+-K(b)
        def __rsub__(self,b):return K(b)+-self
        def __mul__(self,b):return K(self.v*K(b).v)
        __rmul__=__mul__
        def __truediv__(self,b):
            g,s,_=K(b).v.xgcd(M)
            assert g==fmpq_poly([1]),(self,b,g)
            return K(self.v*s)
        def __rtruediv__(self,b):return K(b)/self
        def __eq__(self,b):return self.v==K(b).v
        def __bool__(self):return not self.v.is_zero()
        def __pow__(self,p):
            if p<0:return (1/self)**(-p)
            out=K(1);x=self
            while p:
                if p%2:out*=x
                x*=x;p//=2
            return out
        def __repr__(self):return repr(self.v)
    return K
