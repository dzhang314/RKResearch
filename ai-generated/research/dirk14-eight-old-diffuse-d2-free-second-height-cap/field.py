"""Exact rational functions and polynomial arithmetic for the moving head."""
from flint import fmpq_mpoly as P0,fmpq_mpoly_ctx as CX,fmpq as Q
CTX=CX.get(["q","m"],ordering="lex")
Gq,Gm=CTX.gens()
from pathlib import Path
import sys
PRE=Path(__file__).resolve().parent.parent/"dirk14-eight-old-two-active-copies-six-scalar"
sys.path.insert(0,str(PRE))
from frame import Frame

class K:
    def __init__(self,n=0,d=1):
        if isinstance(n,K):
            self.n,self.d=n.n,n.d
            return
        n=n if isinstance(n,P0)else CTX.from_dict({(0,0):Q(n)})
        d=d if isinstance(d,P0)else CTX.from_dict({(0,0):Q(d)})
        assert d
        if n:
            e=n.gcd(d)
            n,d=n//e,d//e
            a=d.leading_coefficient()
            self.n,self.d=n/a,d/a
        else:self.n,self.d=CTX.from_dict({}),CTX.from_dict({(0,0):Q(1)})
    def __bool__(self):return bool(self.n)
    def __neg__(self):return K(-self.n,self.d)
    def __add__(self,u):
        try:r=K(u)
        except TypeError:return NotImplemented
        return K(self.n*r.d+r.n*self.d,self.d*r.d)
    __radd__=__add__
    def __sub__(self,u):return self+-u
    def __rsub__(self,u):return -self+u
    def __mul__(self,u):
        try:r=K(u)
        except TypeError:return NotImplemented
        return K(self.n*r.n,self.d*r.d)
    __rmul__=__mul__
    def __truediv__(self,u):
        r=K(u);assert r
        return K(self.n*r.d,self.d*r.n)
    def __rtruediv__(self,u):return K(u)/self
    def __pow__(self,n):return K(self.n**n,self.d**n)
    def __eq__(self,u):
        u=K(u)
        return self.n==u.n and self.d==u.d
    def __repr__(self):return f'({self.n})/({self.d})'

Z,O=K(0),K(1)
class E:
    def __init__(self,p=0):
        if isinstance(p,E):p=p.p
        elif isinstance(p,list):p=[K(x)for x in p]
        else:p=[K(p)]
        self.p=p[:]
        while self.p and not self.p[-1]:self.p.pop()
    def __bool__(self):return bool(self.p)
    def __neg__(self):return E([-a for a in self.p])
    def __add__(self,u):
        u=E(u).p
        return E([(self.p[i]if i<len(self.p)else Z)+(u[i]if i<len(u)else Z)for i in range(max(len(self.p),len(u)))])
    __radd__=__add__
    def __sub__(self,u):return self+-u
    def __rsub__(self,u):return -self+u
    def __mul__(self,u):
        u=E(u).p
        if not self or not u:return E()
        z=[Z]*(len(self.p)+len(u)-1)
        for i,a in enumerate(self.p):
            for j,b in enumerate(u):z[i+j]+=a*b
        return E(z)
    __rmul__=__mul__
    def __truediv__(self,u):return E([a/u for a in self.p])
    def __divmod__(self,u):
        u=E(u);assert u
        r=self.p[:];q=[Z]*max(0,len(r)-len(u.p)+1)
        while len(r)>=len(u.p):
            i=len(r)-len(u.p);b=q[i]=r[-1]/u.p[-1]
            for j,a in enumerate(u.p):r[j+i]-=a*b
            assert not r[-1]
            r.pop()
            while r and not r[-1]:r.pop()
        return E(q),E(r)
    def __call__(self,y):
        v=Z
        for a in reversed(self.p):v=v*y+a
        return v
    def J(self):return E([Z]+[a/(i+1)for i,a in enumerate(self.p)])
    def deg(self):return len(self.p)-1
    def cf(self,i):return self.p[i]if i<len(self.p)else Z

def exact_div(a,b):
    Q,r=divmod(a,b); assert not r
    return Q
