"""Independent integer coefficient enumeration of the universal third-debut norm.

No dependency on a computer algebra library. Work in two explicitly monic
finite free algebras and use the determinant definition of their norms.
"""
from itertools import permutations
from math import prod


class Z4:
    """Sparse polynomials in four commuting elementary symmetric coefficients."""
    def __init__(self, value):
        self.a = ({(0,0,0,0): value} if isinstance(value, int) and value else
                  {} if isinstance(value, int) else value)
    def __add__(self, other):
        if isinstance(other, int): other = Z4(other)
        if not isinstance(other, Z4): return NotImplemented
        s = self.a.copy()
        for a,b in other.a.items():
            s[a] = s.get(a,0)+b
            if s[a] == 0: del s[a]
        return Z4(s)
    __radd__ = __add__
    def __neg__(self):
        return Z4({a:-b for a,b in self.a.items()})
    def __sub__(self, other):
        return self+-other
    def __rsub__(self, other):
        return other+-self
    def __mul__(self, other):
        if isinstance(other, int):
            return Z4({a:b*other for a,b in self.a.items()}) if other else Z4(0)
        if not isinstance(other, Z4): return NotImplemented
        s={}
        for (i,j,k,l),a in self.a.items():
            for (p,q,r,t),b in other.a.items():
                e=(i+p,j+q,k+r,l+t)
                s[e]=s.get(e,0)+a*b
        return Z4({a:b for a,b in s.items() if b})
    __rmul__ = __mul__


class Monic:
    """Nested polynomial algebra with basis 1,...,x^(n-1)."""
    def __init__(self, modulus, zero, one):
        self.f=tuple(modulus)
        self.n=len(modulus)
        self.zero=zero
        self.one=one

    def elt(self, coeffs):
        coeffs=list(coeffs)
        while len(coeffs)>self.n:
            i=len(coeffs)-self.n-1
            lv=coeffs.pop()
            for j,k in enumerate(self.f):
                coeffs[i+j]-=lv*k
        return Vec(self, tuple(coeffs)+tuple(self.zero for _ in range(self.n-len(coeffs))))

    def gen(self):
        return self.elt([self.zero,self.one])

    def c(self, a):
        return self.elt([a])

    def norm(self, v):
        # Action in ascending powers, no division or abstract resultant.
        x=self.gen()
        col=[v]
        for _ in range(self.n-1):
            col.append(col[-1]*x)
        return sum((-1)**sum(p[i]>p[j] for i in range(self.n) for j in range(i+1,self.n))
                   *prod(col[k].a[j] for k,j in enumerate(p))
                   for p in permutations(range(self.n)))


class Vec:
    def __init__(self, ring, coeffs):
        self.ring=ring
        self.a=coeffs

    def __add__(self, b):
        if not isinstance(b, Vec) or b.ring is not self.ring:
            b=self.ring.c(b*self.ring.one)
        return Vec(self.ring,tuple(a+b for a,b in zip(self.a,b.a)))
    __radd__=__add__

    def __neg__(self):
        return Vec(self.ring,tuple(-r for r in self.a))

    def __sub__(self,b):
        return self+-b

    def __rsub__(self,b):
        return b+-self

    def __mul__(self,b):
        if not isinstance(b,Vec) or b.ring is not self.ring:
            return Vec(self.ring, tuple(a*b for a in self.a))
        p=[self.ring.zero for _ in range(2*self.ring.n-1)]
        for i,a in enumerate(self.a):
            for j,bj in enumerate(b.a):
                p[i+j]+=a*bj
        return self.ring.elt(p)
    __rmul__=__mul__


def build():
    e1,e2,e3,e4=(Z4({tuple(int(i==j) for i in range(4)):1}) for j in range(4))
    T=Monic([e4,-e3,e2,-e1],Z4(0),Z4(1))
    t=T.gen()
    C=Monic([t*t*t-e1*t*t+e2*t-e3,t*t-e1*t+e2,t-e1],T.c(Z4(0)),T.c(Z4(1)))
    c=C.gen()
    tt=C.c(t)
    u=e1-c-tt
    v=e2-(c+tt)*u-c*tt
    h=c*(u*u-6*v)+u*v
    rst=T.norm(C.norm(h)).a
    terms=[[list(ex),v] for ex,v in sorted(rst.items())]
    assert len(terms)==101
    assert all(sum((i+1)*v for i,v in enumerate(ex))==36 for ex,_ in terms)
    assert max(sum(e) for e,_ in terms)==15
    return terms


if __name__=="__main__":
    from hashlib import sha256
    from pathlib import Path
    import json
    t=build()
    literal=(json.dumps(t,separators=(",",":"),sort_keys=True)+"\n").encode()
    assert literal==Path(__file__).with_name("norm.json").read_bytes()
    print("independent exact integer norm",len(t),sha256(literal).hexdigest())
