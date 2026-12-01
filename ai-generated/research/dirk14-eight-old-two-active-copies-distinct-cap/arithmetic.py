"""Exact quotient arithmetic; every scalar division checks a Bezout unit."""
from flint import fmpq_poly as QP,arb as A,arb_poly as AP

MODULUS=QP([-16,-179,152,168])

class K:
    def __init__(self,p=0):
        if isinstance(p,K):p=p.p
        elif not isinstance(p,QP):p=QP(p if isinstance(p,list)else [p])
        self.p=p%MODULUS
    def __bool__(self):return bool(self.p)
    def __neg__(self):return K(-self.p)
    def __add__(self,v):
        try:t=K(v)
        except TypeError:return NotImplemented
        return K(self.p+t.p)
    __radd__=__add__
    def __sub__(self,v):return self+-v
    def __rsub__(self,v):return -self+v
    def __mul__(self,v):
        try:t=K(v)
        except TypeError:return NotImplemented
        return K(self.p*t.p)
    __rmul__=__mul__
    def __truediv__(self,v):
        t=K(v)
        g,s,_=t.p.xgcd(MODULUS)
        assert g==1
        return K(self.p*s)
    def __rtruediv__(self,v):return K(v)/self
    def __pow__(self,n):return K(self.p**n)
    def __eq__(self,v):return self.p==K(v).p
    def ball(self,z):return AP([A(x)for x in self.p.coeffs()])(z)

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
    def __add__(self,v):
        v=E(v).p
        return E([(self.p[i]if i<len(self.p)else Z)+(v[i]if i<len(v)else Z)for i in range(max(len(self.p),len(v)))])
    __radd__=__add__
    def __sub__(self,v):return self+-v
    def __rsub__(self,v):return -self+v
    def __mul__(self,v):
        v=E(v).p
        if not self or not v:return E()
        p=[Z]*(len(self.p)+len(v)-1)
        for i,x in enumerate(self.p):
            for j,y in enumerate(v):
                p[i+j]+=x*y
        return E(p)
    __rmul__=__mul__
    def __truediv__(self,v):
        return E([a/v for a in self.p])
    def __divmod__(self,v):
        v=E(v)
        assert v
        r=self.p[:];q=[Z]*max(0,len(r)-len(v.p)+1)
        while len(r)>=len(v.p):
            d=len(r)-len(v.p);b=q[d]=r[-1]/v.p[-1]
            for i,a in enumerate(v.p):r[i+d]-=a*b
            assert not r[-1]
            r.pop()
            while r and not r[-1]:r.pop()
        return E(q),E(r)
    def prim(self):return E([Z]+[a/(i+1)for i,a in enumerate(self.p)])
    def __call__(self,v):
        r=Z
        for a in self.p[::-1]:r=r*v+a
        return r
    def ball(self,z):return AP([a.ball(z)for a in self.p])
    def degree(self):return len(self.p)-1
