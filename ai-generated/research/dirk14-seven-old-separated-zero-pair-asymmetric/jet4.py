from flint import arb

class Jet:
    __slots__=('v','g')
    def __init__(self,v,g=None):
        self.v=arb(v)
        self.g=(arb(0),)*4 if g is None else tuple(map(arb,g))
    def __neg__(self):return Jet(-self.v,[-u for u in self.g])
    def __add__(self,w):
        w=w if isinstance(w,Jet)else Jet(w)
        return Jet(self.v+w.v,[a+b for a,b in zip(self.g,w.g)])
    __radd__=__add__
    def __sub__(self,w):return self+(-w)
    def __rsub__(self,w):return (-self)+w
    def __mul__(self,w):
        w=w if isinstance(w,Jet)else Jet(w)
        return Jet(self.v*w.v,[u*w.v+self.v*v for u,v in zip(self.g,w.g)])
    __rmul__=__mul__
    def __truediv__(self,w):
        w=w if isinstance(w,Jet)else Jet(w)
        assert w.v>0 or w.v<0
        t=self.v/w.v
        return Jet(t,[(u-t*v)/w.v for u,v in zip(self.g,w.g)])
    def __rtruediv__(self,w):return Jet(w)/self
    def __eq__(self,w):
        w=w if isinstance(w,Jet)else Jet(w)
        return self.v==w.v and self.g==w.g
    def sqrt(self):
        assert self.v>0
        v=self.v.sqrt()
        return Jet(v,[u/(2*v)for u in self.g])
