"""Pure-standard-library reduced rational functions Q(x)."""
from fractions import Fraction as F
from functools import lru_cache

def trim(a):
    a=list(map(F,a))
    while a and not a[-1]: a.pop()
    return tuple(a)
def add(a,b):
    return trim((a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0)
                for i in range(max(len(a),len(b))))
def scale(a,c): return trim(c*x for x in a)
def mul(a,b):
    if not a or not b: return ()
    if len(a)==1: return scale(b,a[0])
    if len(b)==1: return scale(a,b[0])
    w=[F(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            w[i+j]+=x*y
    return trim(w)
def divrem(a,b):
    assert b
    q=[F(0)]*max(0,len(a)-len(b)+1)
    while a and len(a)>=len(b):
        i=len(a)-len(b)
        c=a[-1]/b[-1]
        q[i]=c
        a=add(a,(F(0),)*i+scale(b,-c))
    return trim(q),a
@lru_cache(maxsize=8192)
def gcd(a,b):
    while b:
        a,b=b,divrem(a,b)[1]
        if len(b)==1: return (F(1),)
    return scale(a,1/a[-1]) if a else ()
def quotient(a,b):
    q,r=divrem(a,b)
    assert not r
    return q

class R:
    def __init__(self,p=0,q=(F(1),)):
        p=trim(p) if isinstance(p,(tuple,list)) else trim([p])
        q=trim(q)
        assert q
        if not p:
            self.p,self.q=(),(F(1),)
            return
        g=gcd(p,q) if len(q)>1 else (F(1),)
        p,q=quotient(p,g),quotient(q,g)
        d=q[-1]
        self.p,self.q=scale(p,1/d),scale(q,1/d)
    def __add__(self,o):
        o=o if isinstance(o,R) else R(o)
        if not self.p: return o
        if not o.p: return self
        if self.q==o.q: return R(add(self.p,o.p),self.q)
        g=gcd(self.q,o.q)
        a,b=quotient(self.q,g),quotient(o.q,g)
        return R(add(mul(self.p,b),mul(o.p,a)),mul(self.q,b))
    __radd__=__add__
    def __neg__(self): return R(scale(self.p,-1),self.q)
    def __sub__(self,o): return self+-o
    def __rsub__(self,o): return -self+o
    def __mul__(self,o):
        o=o if isinstance(o,R) else R(o)
        if not self.p or not o.p: return R(0)
        d=gcd(self.p,o.q); e=gcd(o.p,self.q)
        return R(mul(quotient(self.p,d),quotient(o.p,e)),
                 mul(quotient(self.q,e),quotient(o.q,d)))
    __rmul__=__mul__
    def __truediv__(self,o):
        o=o if isinstance(o,R) else R(o)
        assert o.p
        return self*R(o.q,o.p)
    def __rtruediv__(self,o): return R(o)/self
    def __pow__(self,n):
        if n<0: return (1/self)**(-n)
        a=R(1); b=self
        while n:
            if n%2: a=a*b
            n//=2
            if n: b=b*b
        return a
    def __bool__(self): return bool(self.p)
    def __eq__(self,o):
        o=o if isinstance(o,R) else R(o)
        return self.p==o.p and self.q==o.q
