"""Small exact, sparse polynomials over Q, used only for coefficient replays."""
from collections import defaultdict
from fractions import Fraction as F

def ring(n):
    class P(dict):
        def __init__(self,data=0):
            if isinstance(data,(F,int)):
                data = {(0,)*n:F(data)}
            super().__init__({e:F(c) for e,c in data.items() if c})
        def __add__(self,r):
            a=defaultdict(F,self)
            for k,c in P(r).items(): a[k]+=c
            return P(a)
        __radd__=__add__
        def __neg__(self): return P({e:-c for e,c in self.items()})
        def __sub__(self,r): return self+(-P(r))
        def __rsub__(self,r): return P(r)+(-self)
        def __mul__(self,r):
            a=defaultdict(F)
            for e,c in self.items():
                for f,v in P(r).items(): a[tuple(i+j for i,j in zip(e,f))]+=c*v
            return P(a)
        __rmul__=__mul__
        def __pow__(self,p):
            assert isinstance(p,int) and p>=0
            a=P(1)
            for _ in range(p): a*=self
            return a
        def sub(self,i,x):
            vals=list(vs); vals[i]=P(x); res=P()
            for e,c in self.items():
                term=P(c)
                for v,n in zip(vals,e): term*=v**n
                res+=term
            return res
    vs=tuple(P({tuple(int(i==j) for i in range(n)):1}) for j in range(n))
    return vs
