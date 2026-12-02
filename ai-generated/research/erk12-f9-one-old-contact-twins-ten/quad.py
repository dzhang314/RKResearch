from fractions import Fraction
from flint import fmpq

R=fmpq(29301,16819)

def rat(x):
    return fmpq(x.numerator,x.denominator) if isinstance(x,Fraction) else fmpq(x)

class Q:
    __slots__=('a','b')
    def __init__(self,a=0,b=0):
        if isinstance(a,Q):
            assert b==0
            self.a,self.b=a.a,a.b
        else:
            self.a,self.b=rat(a),rat(b)
    def __add__(x,y):
        y=Q(y)
        return Q(x.a+y.a,x.b+y.b)
    __radd__=__add__
    def __neg__(x):
        return Q(-x.a,-x.b)
    def __sub__(x,y):
        return x+-Q(y)
    def __rsub__(x,y):
        return Q(y)+-x
    def __mul__(x,y):
        y=Q(y)
        return Q(x.a*y.a+R*x.b*y.b,x.a*y.b+x.b*y.a)
    __rmul__=__mul__
    def __truediv__(x,y):
        y=Q(y)
        d=y.a*y.a-R*y.b*y.b
        assert d
        return x*Q(y.a/d,-y.b/d)
    def __rtruediv__(x,y):
        return Q(y)/x
    def __pow__(x,n):
        assert isinstance(n,int)
        if n<0:return (1/x)**-n
        a=Q(1)
        while n:
            if n%2:a=a*x
            x=x*x;n//=2
        return a
    def __eq__(x,y):
        y=Q(y)
        return x.a==y.a and x.b==y.b
    def __bool__(x):
        return x.a!=0 or x.b!=0
    def sign(x):
        a,b=x.a,x.b
        if a==0:return int(b>0)-int(b<0)
        if b==0 or (a>0)==(b>0):return int(a>0)-int(a<0)
        d=a*a-R*b*b
        assert d
        return (int(a>0)-int(a<0))*(int(d>0)-int(d<0))
    def __lt__(x,y):
        return (x-y).sign()<0
    def __gt__(x,y):
        return (x-y).sign()>0
    def __abs__(x):
        return x if x.sign()>=0 else -x
    def __repr__(x):
        return f'Q({x.a},{x.b})'
    def __float__(x):
        return float(x.a)+float(x.b)*float(R)**.5
