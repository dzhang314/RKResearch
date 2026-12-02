"""Small standard-library finite product and polynomial operations."""
from functools import lru_cache
import struct
class Split(Exception):
    def __init__(self, polys):
        self.polys=polys


class E:
    """Monic squarefree finite product algebra; split only for a used nonunit."""
    def __init__(self,B,mod):
        assert len(mod)>=2 and mod[-1]==1
        self.B=B
        self.mod=mod
        self.d=len(mod)-1
        self.high=[B.rem([0]*i+[1],mod) for i in range(self.d,2*self.d-1)]
        assert self.d*(B.p-1)**2<2**64
    def c(self,a):
        return self.B.c(a)
    def rem(self,f):
        return self.B.rem(f,self.mod) if len(f)>self.d else f
    def gen(self):
        return self.rem([0,1])
    def add(self,a,b):
        return self.B.add(a,b)
    def sub(self,a,b):
        return self.B.add(a,self.B.sc(b,-1))
    def sc(self,a,s):
        return self.B.sc(a,s)
    def mul(self,a,b):
        if not a or not b:return []
        if len(a)==1:return self.sc(b,a[0])
        if len(b)==1:return self.sc(a,b[0])
        n=len(a)+len(b)-1
        if min(len(a),len(b))>=4:
            v=sum(x<<(64*i) for i,x in enumerate(a))
            w=sum(x<<(64*i) for i,x in enumerate(b))
            c=struct.unpack("<"+"Q"*n,(v*w).to_bytes(8*n,"little"))
        else:
            c=[0]*n
            for i,x in enumerate(a):
                for j,y in enumerate(b):c[i+j]+=x*y
        out=list(c[:self.d])
        for i,x in enumerate(c[self.d:]):
            if x:
                for j,h in enumerate(self.high[i]):out[j]+=x*h
        return self.B.trim(out)
    def sum(self,ts):
        return self.B.sum(ts)
    def prod(self,ts):
        ans=[1]
        for v in ts:ans=self.mul(ans,v)
        return ans
    def powers(self,a,n):
        out=[[1]]
        for _ in range(n):out.append(self.mul(out[-1],a))
        return out
    def val(self,f,a):
        out=[]
        for v in reversed(f):
            out=self.add(self.mul(out,a),self.c(v))
        return out
    def inv(self,x):
        assert x
        return list(self._inv(tuple(x)))

    @lru_cache(maxsize=2048)
    def _inv(self,x):
        B=self.B
        if len(x)==1:return (B.inv(x[0]),)
        a,b=self.mod,list(x)
        v,w=[],[1]
        while b:
            q,r=B.div(a,b)
            a,b=b,r
            v,w=w,B.add(v,B.sc(B.mul(q,w),-1))
        assert a
        if len(a)>1:
            g=B.sc(a,B.inv(a[-1]))
            other=B.exact(self.mod,g)
            assert len(other)>1
            raise Split((g,other))
        z=tuple(self.rem(self.sc(v,B.inv(a[0]))))
        assert self.mul(list(x),list(z))==[1]
        return z


class P:
    """Polynomials over E, ordinary monic Euclidean operations."""
    def __init__(self,E):
        self.E=E
    def co(self,a,i):
        return a[i] if i<len(a) else []
    def trim(self,a):
        a=list(a)
        while a and not a[-1]:a.pop()
        return a
    def add(self,a,b):
        return self.trim(self.E.add(self.co(a,i),self.co(b,i)) for i in range(max(len(a),len(b))))
    def sc(self,a,b):
        return self.trim(self.E.sc(x,b) for x in a)
    def scale(self,a,b):
        return self.trim(self.E.mul(x,b) for x in a)
    def sub(self,a,b):
        return self.add(a,self.sc(b,-1))
    def sum(self,L):
        a=[]
        for b in L:a=self.add(a,b)
        return a
    def mul(self,a,b):
        if not a or not b:return []
        if len(a)==1:return self.scale(b,a[0])
        if len(b)==1:return self.scale(a,b[0])
        E=self.E
        out=[[] for _ in range(len(a)+len(b)-1)]
        for i,x in enumerate(a):
            if not x:continue
            for j,y in enumerate(b):
                if y:out[i+j]=E.add(out[i+j],E.mul(x,y))
        return self.trim(out)
    def product(self,L):
        out=[[1]]
        for a in L:out=self.mul(out,a)
        return out
    def rem(self,f,g):
        if len(f)<len(g):return f
        f=list(f)
        E=self.E
        d=len(g)-1
        inv=E.inv(g[-1])
        for n in range(len(f)-1,d-1,-1):
            if f[n]:
                a=E.mul(f[n],inv)
                j=n-d
                for i in range(d):
                    if g[i]:f[j+i]=E.sub(f[j+i],E.mul(a,g[i]))
            f.pop()
        return self.trim(f)
    def gcd(self,a,b):
        while b:a,b=b,self.rem(a,b)
        return self.scale(a,self.E.inv(a[-1])) if a else []
    def ev(self,f,a):
        E=self.E
        out=[]
        for x in reversed(f):out=E.add(E.mul(out,a),x)
        return out


