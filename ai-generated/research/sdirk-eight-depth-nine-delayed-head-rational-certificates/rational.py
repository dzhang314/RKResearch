"""Exact rational finite-free algebras. Record every distinct base-field unit division."""
from flint import fmpq_poly as N

def record(v):
    return [int(v.denom()),list(map(int,v.numer()))]

def algebras(G,book):
    mod=N(G);assert mod.degree()==len(G)-1
    seen={}
    class A:
        def __init__(self,v):
            self.v=v.v if isinstance(v,A) else ((v if isinstance(v,N)else N([v]))%mod)
        def __add__(self,b):return A(self.v+A(b).v)
        __radd__=__add__
        def __neg__(self):return A(-self.v)
        def __sub__(self,b):return self+(-A(b))
        def __rsub__(self,b):return A(b)+(-self)
        def __mul__(self,b):return A(self.v*A(b).v)
        __rmul__=__mul__
        def __bool__(self):return not self.v.is_zero()
        def __eq__(self,b):return self.v==A(b).v
        def inv(self):
            key=str(self.v)
            if key in seen:return A(seen[key])
            h,s,t=self.v.xgcd(mod)
            if h!=N([1]):raise ValueError('nonunit',mod.degree(),h.degree())
            assert s*self.v+t*mod==1
            book.append([record(self.v),record(s),record(t)])
            seen[key]=s
            return A(s)
        def __truediv__(self,b):return self*A(b).inv()
        def __pow__(self,n):return power(self,n)
    def ext(h):
        assert len(h)in(2,3) and h[-1]==1
        class T:
            def __init__(self,x,y=None):
                if isinstance(x,T):self.a,self.b=x.a,x.b
                else:self.a,self.b=A(x),A(0 if y is None else y)
                if len(h)==2:
                    self.a-=self.b*h[0];self.b=A(0)
            def __add__(self,w):
                w=T(w);return T(self.a+w.a,self.b+w.b)
            __radd__=__add__
            def __neg__(self):return T(-self.a,-self.b)
            def __sub__(self,b):return self+(-T(b))
            def __rsub__(self,b):return T(b)+(-self)
            def __mul__(self,w):
                w=T(w)
                if len(h)==2:return T(self.a*w.a)
                q=self.b*w.b;return T(self.a*w.a-q*h[0],self.a*w.b+self.b*w.a-q*h[1])
            __rmul__=__mul__
            def __bool__(self):return bool(self.a)or bool(self.b)
            def __eq__(self,w):w=T(w);return self.a==w.a and self.b==w.b
            def inv(self):
                if len(h)==2:return T(self.a.inv())
                z=T(self.a-self.b*h[1],-self.b);d=z*self;assert not d.b
                return z*T(d.a.inv())
            def __pow__(self,n):return power(self,n)
            def __truediv__(self,w):return self*T(w).inv()
        return T
    return A,ext

def power(x,n):
    r=type(x)(1);a=x
    while n:
        if n%2:r=r*a
        n//=2
        if n:a=a*a
    return r

def solve(M,v):
    a=[list(row)+[w]for row,w in zip(M,v)];n=len(v);T=type(v[0]);zero=T(0)
    for k in range(n):
        for j in range(k,n):
            try:idx=a[j][k].inv();break
            except ValueError:pass
        else:raise ValueError('no unit pivot',k,n)
        a[k],a[j]=a[j],a[k];a[k]=[x*idx for x in a[k]]
        for j in range(k+1,n):
            t=a[j][k]
            for i in range(k+1,n+1):a[j][i]-=t*a[k][i]
    x=[zero]*n
    for k in reversed(range(n)):x[k]=a[k][-1]-sum((a[k][j]*x[j] for j in range(k+1,n)),zero)
    return x
