"""Exact rational and quotient-polynomial arithmetic for the fifth prefix."""
from fractions import Fraction as F
from math import gcd as igcd,lcm

def trim(a):
    a=list(a)
    while a and not a[-1]:
        a.pop()
    return a

def add(a,b):
    z=[0]*max(len(a),len(b))
    for i,c in enumerate(a):
        z[i]+=c
    for i,c in enumerate(b):
        z[i]+=c
    return trim(z)

def scale(a,c):
    return trim([k*c for k in a]) if c else []

def sub(a,b):
    return add(a,scale(b,-1))

def mul(a,b):
    if not a or not b:
        return []
    z=[0]*(len(a)+len(b)-1)
    for i,v in enumerate(a):
        for j,w in enumerate(b):
            z[i+j]+=v*w
    return trim(z)

def numdiv(a,b):
    return F(a,b) if isinstance(a,int) and isinstance(b,int) else a/b

def divide(a,b):
    assert b
    a=trim(a)
    z=[0]*max(0,len(a)-len(b)+1)
    while len(a)>=len(b):
        i=len(a)-len(b)
        c=numdiv(a[-1],b[-1])
        z[i]=c
        for j,v in enumerate(b):
            a[i+j]-=c*v
        a=trim(a)
    return trim(z),a

def exact(a,b):
    z,r=divide(a,b)
    assert not r
    return z

def monic(a):
    return scale(a,numdiv(1,a[-1])) if a else []

def primitive(p):
    p=trim(p)
    if not p:
        return []
    d=lcm(*(F(v).denominator for v in p))
    a=[int(F(v)*d) for v in p]
    g=igcd(*a)
    if a[-1]<0:
        g=-g
    return [z//g for z in a]

def rational_gcd(a,b):
    a,b=primitive(a),primitive(b)
    while b:
        r=a
        while len(r)>=len(b):
            r=primitive(sub(scale(r,b[-1]),[0]*(len(r)-len(b))+scale(b,r[-1])))
        a,b=b,r
    return monic(a)

def gcd(a,b):
    if all(isinstance(v,(int,F)) for v in a+b):
        return rational_gcd(a,b)
    while b:
        a,b=b,divide(a,b)[1]
    return monic(a)

def egcd(a,b):
    s,t=[1],[]
    while b:
        q,r=divide(a,b)
        a,b,s,t=b,r,t,sub(s,mul(q,t))
    fac=numdiv(1,a[-1])
    return scale(a,fac),scale(s,fac)

def evaluate(a,x):
    v=0
    for c in reversed(a):
        v=v*x+c
    return v

def I(a):
    return [0]+[numdiv(c,i+1) for i,c in enumerate(a)] if a else []

def get(a,i):
    return a[i] if 0<=i<len(a) else 0

class RatX:
    """Reduced fractions over Q[X] (for independent global degree checking)."""
    def __init__(self,n=0,d=(1,)):
        n=trim([F(v) for v in n] if isinstance(n,(list,tuple)) else [F(n)])
        d=trim([F(v) for v in d])
        assert d
        a=gcd(n,d)
        n,d=exact(n,a),exact(d,a)
        k=1/d[-1]
        self.n=scale(n,k)
        self.d=scale(d,k)
    def __bool__(self):
        return bool(self.n)
    def __neg__(self):
        return RatX(scale(self.n,-1),self.d)
    def __add__(self,b):
        if not isinstance(b,RatX):
            b=RatX(b)
        return RatX(add(mul(self.n,b.d),mul(self.d,b.n)),mul(self.d,b.d))
    __radd__=__add__
    def __sub__(self,b):
        return self+-b
    def __rsub__(self,b):
        return -self+b
    def __mul__(self,b):
        if not isinstance(b,RatX):
            b=RatX(b)
        return RatX(mul(self.n,b.n),mul(self.d,b.d))
    __rmul__=__mul__
    def __truediv__(self,b):
        if not isinstance(b,RatX):
            b=RatX(b)
        assert b
        return RatX(mul(self.n,b.d),mul(self.d,b.n))
    def __rtruediv__(self,b):
        return RatX(b)/self
    def __pow__(self,n):
        assert n>=0
        a=RatX(1)
        for _ in range(n):
            a=a*self
        return a

class QMod:
    """An element of Q[x]/(f). Each division must replay a Bezout unit check."""
    def __init__(self,f,a=0):
        self.f=f
        self.a=divide(trim([F(v) for v in a] if isinstance(a,(tuple,list)) else [F(a)]),f)[1]
    def elt(self,b):
        if isinstance(b,QMod):
            assert b.f==self.f
            return b
        return QMod(self.f,b)
    def __bool__(self):
        return bool(self.a)
    def __neg__(self):
        return QMod(self.f,scale(self.a,-1))
    def __add__(self,b):
        b=self.elt(b)
        return QMod(self.f,add(self.a,b.a))
    __radd__=__add__
    def __sub__(self,b):
        return self+-b
    def __rsub__(self,b):
        return -self+b
    def __mul__(self,b):
        b=self.elt(b)
        return QMod(self.f,mul(self.a,b.a))
    __rmul__=__mul__
    def __truediv__(self,b):
        b=self.elt(b)
        assert b
        a,c=egcd(b.a,self.f)
        assert a==[1] and divide(mul(b.a,c),self.f)[1]==[1]
        return QMod(self.f,mul(self.a,c))
    def __rtruediv__(self,b):
        return self.elt(b)/self
    def __pow__(self,n):
        assert n>=0
        a=self.elt(1)
        for _ in range(n):
            a=a*self
        return a

