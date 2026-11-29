"""Small exact three-quadratic tower for DIRK14 reverse reads; scratch."""
from flint import fmpq

def q(a):
    if isinstance(a,fmpq):return a
    return fmpq(str(a))

class F0:
    __call__=staticmethod(q)
Q=F0()

class Field:
    def __init__(self,base,r,s,name):
        self.base=base;self.r=base(r);self.s=base(s);self.name=name
        self.gen=Elt(self,base(0),base(1))
    def __call__(self,x):
        if isinstance(x,Elt) and x.K is self:return x
        return Elt(self,self.base(x),self.base(0))
    def __repr__(self):return 'F('+self.name+')'

class Elt:
    __slots__='K','a','b'
    def __init__(self,k,a,b):
        self.K,self.a,self.b=k,a,b
    def cvt(self,x):
        try:return self.K(x)
        except (ValueError,TypeError):return None
    def __bool__(self):return bool(self.a) or bool(self.b)
    def __add__(self,x):
        u=self.cvt(x)
        if u is None:return x+self if isinstance(x,Elt) and x.cvt(self) is not None else NotImplemented
        return Elt(self.K,self.a+u.a,self.b+u.b)
    __radd__=__add__
    def __neg__(self):return Elt(self.K,-self.a,-self.b)
    def __sub__(self,x):
        u=self.cvt(x)
        if u is None:return x.cvt(self)-x if isinstance(x,Elt) and x.cvt(self) is not None else NotImplemented
        return Elt(self.K,self.a-u.a,self.b-u.b)
    def __rsub__(self,x):
        u=self.cvt(x)
        if u is None:return NotImplemented
        return Elt(self.K,u.a-self.a,u.b-self.b)
    def __mul__(self,x):
        u=self.cvt(x)
        if u is None:return x*self if isinstance(x,Elt) and x.cvt(self) is not None else NotImplemented
        K=self.K;a,b,c,d=self.a,self.b,u.a,u.b
        zz=b*d
        return Elt(K,a*c+zz*K.s,a*d+b*c+zz*K.r)
    __rmul__=__mul__
    def inv(self):
        K=self.K;a,b=self.a,self.b
        c=a+b*K.r
        nn=a*c-b*b*K.s
        if not nn:raise ZeroDivisionError('quadratic norm')
        return Elt(K,c/nn,-b/nn)
    def __truediv__(self,x):
        u=self.cvt(x)
        if u is None:return x.cvt(self)/x if isinstance(x,Elt) and x.cvt(self) is not None else NotImplemented
        return self*u.inv()
    def __rtruediv__(self,x):
        u=self.cvt(x)
        if u is None:return NotImplemented
        return u*self.inv()
    def __pow__(self,m):
        if m<0:return self.inv()**(-m)
        a=self.K(1);b=self
        while m:
            if m&1:a=a*b
            m>>=1
            if m:b=b*b
        return a
    def __eq__(self,x):
        u=self.cvt(x)
        if u is None:return x==self if isinstance(x,Elt) and x.cvt(self) is not None else NotImplemented
        return self.a==u.a and self.b==u.b
    def __repr__(self):return '('+str(self.a)+'+'+str(self.b)+'*'+self.K.name+')'

class Poly:
    __slots__='K','c'
    def __init__(self,K,co):
        self.K,self.c=K,[K(x) for x in co]
        while self.c and not self.c[-1]:self.c.pop()
    def cvt(self,x):
        if isinstance(x,Poly):
            return x if x.K is self.K else Poly(self.K,x.c)
        return Poly(self.K,[x])
    def __bool__(self):return bool(self.c)
    def __getitem__(self,j):return self.c[j] if j<len(self.c) else self.K(0)
    def deg(self):return len(self.c)-1
    def lc(self):return self.c[-1]
    def __neg__(self):return Poly(self.K,[-x for x in self.c])
    def __add__(self,x):
        u=self.cvt(x)
        return Poly(self.K,[self[i]+u[i] for i in range(max(len(self.c),len(u.c)))])
    __radd__=__add__
    def __sub__(self,x):return self+-self.cvt(x)
    def __rsub__(self,x):return self.cvt(x)+-self
    def __mul__(self,x):
        u=self.cvt(x)
        if not self or not u:return self.cvt(0)
        out=[self.K(0)]*(len(self.c)+len(u.c)-1)
        for i,a in enumerate(self.c):
            if not a:continue
            for j,b in enumerate(u.c):
                if b:out[i+j]=out[i+j]+a*b
        return Poly(self.K,out)
    __rmul__=__mul__
    def divc(self,x):
        t=1/self.K(x)
        return self*t
    def __pow__(self,m):
        r=self.cvt(1)
        for _ in range(m):r=r*self
        return r
    def __eq__(self,x):return self.c==self.cvt(x).c
    def __call__(self,x):
        a=0
        for c in reversed(self.c):a=a*x+c
        return a
    def J(self):return Poly(self.K,[0]+[a/(i+1) for i,a in enumerate(self.c)])
    def __divmod__(self,x):
        r=self
        out=[self.K(0)]*max(0,self.deg()-x.deg()+1)
        inv=1/x.lc()
        while r.deg()>=x.deg():
            d=r.deg()-x.deg();w=r.lc()*inv
            out[d]=w
            r=r-Poly(self.K,[0]*d+[w])*x
        return Poly(self.K,out),r
    def div(self,x):
        d,r=divmod(self,x)
        assert not r
        return d

def hull(K,ns):
    y=Poly(K,[0,1]);r=Poly(K,[1])
    for a in ns:r=r*(y-a)
    return r

def fit(K,ns,vals):
    h=hull(K,ns);y=Poly(K,[0,1])
    r=y*0
    for a,v in zip(ns,vals):
        if not v:continue
        p=h.div(y-a);r=r+p*(v/p(a))
    return r

def valpoly(f, x):
    t=0
    for a in reversed(f.c):t=t*x+a
    return t

def prod(xs):
    t=1
    for x in xs:t=t*x
    return t

def mat_solve(a,bb):
    M=[list(row)+[b] for row,b in zip(a,bb)]
    n=len(a)
    for k in range(n):
        j=next(j for j in range(k,n) if M[j][k])
        M[k],M[j]=M[j],M[k]
        d=1/M[k][k]
        M[k]=[v*d for v in M[k]]
        for r in range(n):
            if r!=k and M[r][k]:
                v=M[r][k]
                M[r]=[a-v*b for a,b in zip(M[r],M[k])]
    return [r[-1] for r in M]

def deter3(rows):
    a,b,c=rows
    return a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0])
