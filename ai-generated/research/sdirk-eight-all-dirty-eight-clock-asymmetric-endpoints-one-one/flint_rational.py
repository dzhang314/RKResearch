"""Canonical rational functions with FLINT's exact multivariate gcd."""
from flint import fmpq as Q,fmpq_mpoly_ctx,fmpq_mpoly
C=fmpq_mpoly_ctx.get(('h','d','U'),ordering='lex')
mp=lambda z:z if isinstance(z,fmpq_mpoly) else C.constant(z)
class Rat:
    __slots__=('n','d')
    def __init__(self,n=0,d=1):
        n,d=mp(n),mp(d);assert d
        if not n:
            self.n,self.d=mp(0),mp(1);return
        if not n.is_constant() and not d.is_constant():
            g=n.gcd(d)
            if not g.is_constant():
                n,r=divmod(n,g);assert not r
                d,r=divmod(d,g);assert not r
        c=d.leading_coefficient()
        self.n,self.d=n/c,d/c
    def __bool__(self):return bool(self.n)
    def __add__(self,y):
        y=coerce(y)
        if not self:return y
        if not y:return self
        if self.d==y.d:return Rat(self.n+y.n,self.d)
        return Rat(self.n*y.d+y.n*self.d,self.d*y.d)
    __radd__=__add__
    def __neg__(self):return Rat(-self.n,self.d)
    def __sub__(self,y):return self+-coerce(y)
    def __rsub__(self,y):return coerce(y)+-self
    def __mul__(self,y):
        y=coerce(y)
        return Rat(self.n*y.n,self.d*y.d)
    __rmul__=__mul__
    def __truediv__(self,y):
        y=coerce(y);return Rat(self.n*y.d,self.d*y.n)
    def __rtruediv__(self,y):return coerce(y)/self
    def __pow__(self,k):return Rat(self.n**k,self.d**k) if k>=0 else Rat(self.d**(-k),self.n**(-k))
def coerce(y):return y if isinstance(y,Rat) else Rat(y)
from itertools import zip_longest
Z=Rat()
def trim(A):
    while A and not A[-1]:A.pop()
    return A
def add(A,B):return trim([a+b for a,b in zip_longest(A,B,fillvalue=Z)])
def mul(A,B):
    if not A or not B:return []
    R=[Z]*(len(A)+len(B)-1)
    for j,v in enumerate(A):
        for k,w in enumerate(B):R[j+k]+=v*w
    return trim(R)
def scal(A,v):return trim([a*v for a in A])
def top(A,d):return A[d] if d<len(A) else Z
def ev(A,z):
    x=Z
    for a in reversed(A):x=x*z+a
    return x
def divide(A,B):
    Q0=[Z]*(len(A)-len(B)+1);A=A.copy()
    while len(A)>=len(B):
        j=len(A)-len(B);u=A[-1]/B[-1];Q0[j]=u
        for k,b in enumerate(B):A[k+j]-=u*b
        trim(A)
    return Q0,A
