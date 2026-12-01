"""Exact real quadratic field for the two moved scalar nodes."""
from fractions import Fraction as Q
D=Q(201020728,64508895)
class K:
    __slots__=('a','b')
    def __init__(self,a=0,b=0):
        if isinstance(a,K):self.a,self.b=a.a,a.b
        else:self.a,self.b=Q(a),Q(b)
    def __add__(self,k):
        k=K(k);return K(self.a+k.a,self.b+k.b)
    __radd__=__add__
    def __neg__(self):return K(-self.a,-self.b)
    def __sub__(self,k):return self+-K(k)
    def __rsub__(self,k):return K(k)+-self
    def __mul__(self,k):
        k=K(k);return K(self.a*k.a+D*self.b*k.b,self.a*k.b+self.b*k.a)
    __rmul__=__mul__
    def inv(self):
        z=self.a*self.a-D*self.b*self.b
        return K(self.a/z,-self.b/z)
    def __truediv__(self,k):return self*K(k).inv()
    def __rtruediv__(self,k):return K(k)*self.inv()
    def __pow__(self,n):
        if n<0:return self.inv()**(-n)
        u=K(1);z=self
        while n:
            if n%2:u=u*z
            z=z*z;n//=2
        return u
    def __eq__(self,k):
        k=K(k);return self.a==k.a and self.b==k.b
    def __bool__(self):return bool(self.a or self.b)
    def sgn(self):
        a,b=self.a,self.b
        if a*b>=0:return (a+b>0)-(a+b<0)
        d=a*a-D*b*b
        return ((d>0)-(d<0))*((a>0)-(a<0))
    def __lt__(self,k):return (self-k).sgn()<0
    def __hash__(self):return hash((self.a,self.b))
    def __float__(self):return float(self.a)+float(D)**.5*float(self.b)
    def __repr__(self):return f'({self.a},{self.b})'
Z,O=K(),K(1)
