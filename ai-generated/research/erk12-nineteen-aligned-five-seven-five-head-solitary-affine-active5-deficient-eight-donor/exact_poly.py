"""Exact K[p] with K=Q or Q[a]/(66a^4-132a^3+84a^2-18a+1)."""

import sys
from flint import fmpq, fmpq_poly, fmpz_mod_poly_ctx

D = 1 if 'mid' in sys.argv else 4
REL = () if D == 1 else tuple(fmpq(v,66) for v in [-1,18,-84,132])
F = fmpq_poly(list(-v for v in REL) + [1])
ZERO, ONE = fmpq_poly(), fmpq_poly([1])


class PP:
    def __init__(self, a=0):
        self.v = (fmpq_poly([a]),) + (ZERO,)*(D-1)

    @staticmethod
    def new(v):
        obj = object.__new__(PP)
        obj.v = tuple(v)
        assert len(obj.v) == D
        return obj

    @staticmethod
    def gen():
        return PP.new((fmpq_poly([0,1]),) + (ZERO,)*(D-1))

    @staticmethod
    def xi():
        if D==1:
            return PP(fmpq(1,2))
        return PP.new((ZERO,ONE,ZERO,ZERO))

    def degree(self):
        return max(s.degree() for s in self.v)

    def __bool__(self):
        return any(self.v)

    def __neg__(self):
        return PP.new(-a for a in self.v)

    def __add__(self, w):
        w=coerce(w)
        return PP.new(a+b for a,b in zip(self.v,w.v))
    __radd__=__add__

    def __sub__(self,w):
        return self+-coerce(w)

    def __rsub__(self,w):
        return coerce(w)+(-self)

    def __eq__(self,w):
        return self.v==coerce(w).v

    def __mul__(self,w):
        w=coerce(w)
        if not any(w.v[1:]):
            return PP.new(x*w.v[0] for x in self.v)
        if not any(self.v[1:]):
            return PP.new(self.v[0]*y for y in w.v)
        c=[ZERO]*(2*D-1)
        for i,a in enumerate(self.v):
            if a:
                for j,b in enumerate(w.v):
                    if b:c[i+j]=c[i+j]+a*b
        for k in range(2*D-2,D-1,-1):
            if c[k]:
                for j,a in enumerate(REL):
                    c[k-D+j]=c[k-D+j]+a*c[k]
        return PP.new(c[:D])
    __rmul__=__mul__

    def __truediv__(self,k):
        assert isinstance(k,int)
        return PP.new(a/k for a in self.v)

    def __pow__(self,k):
        assert k>=0
        a,b = PP(1),self
        while k:
            if k%2:a=a*b
            k//=2
            if k:b=b*b
        return a

    def monic(self):
        L=fmpq_poly([a[self.degree()] for a in self.v])
        if L.degree()<=0:
            return PP.new(a/L[0] for a in self.v)
        g,s,_ = L.xgcd(F)
        assert g.degree()==0
        s=s/g[0]
        return self*PP.new(fmpq_poly([s[j]]) for j in range(D))

    def reverse(self,d):
        return PP.new(fmpq_poly([a[d-i] for i in range(d+1)]) for a in self.v)

    def trunc(self,k):
        return PP.new(a.truncate(k) for a in self.v)

    def __floordiv__(self,w):
        if not any(w.v[1:]):
            return PP.new(x//w.v[0] for x in self.v)
        assert w == w.monic()
        da, db=self.degree(),w.degree()
        if da<db:return PP(0)
        k=da-db+1
        z,a,n=PP(1),w.reverse(db),1
        while n<k:
            n=min(n*2,k)
            z=(z*(PP(2)-(a.trunc(n)*z).trunc(n))).trunc(n)
        q=(self.reverse(da).trunc(k)*z).trunc(k)
        return q.reverse(k-1)

    def mod_at(self,p,x):
        coeff=[]
        for i in range(self.degree()+1):
            v=0
            for a in reversed(self.v):
                q=a[i]
                v=(x*v+int(q.numerator)*pow(int(q.denominator),-1,p))%p
            coeff.append(v)
        return fmpz_mod_poly_ctx(p)(coeff)

def coerce(x):
    return x if isinstance(x,PP) else PP(x)
