"""Exact sextic coefficient field for the two genuine real rank-loss heads."""
from flint import fmpq as Q, fmpq_poly as P
p=P([2800,-9600,12650,-8490,3115,-600,48])/48
f=p.factor()[1]
assert len(f)==1 and f[0][0].degree()==6 and f[0][1]==1
class K:
    __slots__=("v",)
    def __init__(self,z=0):
        self.v=z.v if isinstance(z,K)else ((z if isinstance(z,P)else P([Q(str(z))]))%p)
    def __bool__(self):return bool(self.v)
    def __eq__(self,z):return self.v==K(z).v
    def __add__(self,z):return K(self.v+K(z).v)
    __radd__=__add__
    def __neg__(self):return K(-self.v)
    def __sub__(self,z):return self+-K(z)
    def __rsub__(self,z):return K(z)+-self
    def __mul__(self,z):return K(self.v*K(z).v)
    __rmul__=__mul__
    def inv(self):
        g,a,b=self.v.xgcd(p)
        assert g==1
        return K(a)
    def __truediv__(self,z):return self*K(z).inv()
    def __rtruediv__(self,z):return K(z)*self.inv()
    def __pow__(self,n):
        if n<0:return self.inv()**-n
        y=K(1); a=self
        while n:
            if n&1:y=y*a
            a=a*a;n//=2
        return y
    def pack(self):return [str(a)for a in self.v.coeffs()]
    def __repr__(self):return f"K({str(self.v)})"
T=K(P([0,1]));Z=K(0);O=K(1)
