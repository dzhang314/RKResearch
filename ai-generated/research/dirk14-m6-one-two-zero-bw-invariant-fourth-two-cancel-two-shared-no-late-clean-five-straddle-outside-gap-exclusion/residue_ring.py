"""Independent squarefree quotient ring over a fixed prime, and its polynomial layer."""
def init(engine,prime,mod):
    global E,p,M
    E,p,M=engine,prime,mod

def quotrem(f,g):
    assert g
    q=()
    while f and len(f)>=len(g):
        u=(0,)*(len(f)-len(g))+(E.div(f[-1],g[-1]),)
        q=E.add(q,u)
        f=E.add(f,E.sc(E.mul(g,u),-1))
    return q,f
def gcd(f,g):
    while g:f,g=g,E.rem(f,g)
    return E.sc(f,E.inv(f[-1])) if f else ()
def squarefree(f):
    df=E.trim(i*f[i]%p for i in range(1,len(f)))
    m,rem=quotrem(f,gcd(f,df))
    assert not rem and gcd(m,E.trim(i*m[i]%p for i in range(1,len(m))))==(1,)
    return E.sc(m,E.inv(m[-1]))

class B:
    def __init__(self,v=0):
        if isinstance(v,B):self.a=v.a
        elif isinstance(v,int):self.a=E.trim((v%p,))
        else:self.a=E.rem(E.trim(v),M)
    def __bool__(self):return bool(self.a)
    def __eq__(self,b):
        if isinstance(b,Poly):return NotImplemented
        return self.a==B(b).a
    def __add__(self,b):
        if isinstance(b,Poly):return NotImplemented
        return B(E.add(self.a,B(b).a))
    __radd__=__add__
    def __neg__(self):return B(E.sc(self.a,-1))
    def __sub__(self,b):
        if isinstance(b,Poly):return NotImplemented
        return self+-B(b)
    def __rsub__(self,b):
        if isinstance(b,Poly):return NotImplemented
        return B(b)+-self
    def __mul__(self,b):
        if isinstance(b,Poly):return NotImplemented
        return B(E.mul(self.a,B(b).a))
    __rmul__=__mul__
    def inverse(self):
        u,v=M,self.a
        f,g=(),(1,)
        while v:
            q,r=quotrem(u,v)
            u,v=v,r
            f,g=g,E.add(f,E.sc(E.mul(q,g),-1))
        assert len(u)==1 and u[0]
        y=B(E.sc(f,E.inv(u[0])))
        assert y*self==1
        return y
    def __truediv__(self,d):return self*B(d).inverse()
    def __rtruediv__(self,r):return B(r)*self.inverse()
    def __pow__(self,n):
        if n<0:return self.inverse()**(-n)
        v=B(1)
        a=self
        while n:
            if n&1:v=v*a
            n//=2
            a=a*a
        return v
    def norm(self):
        assert self.a
        return E.resultant(M,self.a)

class Poly:
    def __init__(self,q=0):
        if isinstance(q,Poly):self.a=q.a
        else:
            if isinstance(q,(int,B)):q=(q,)
            v=[B(x) for x in q]
            while v and not v[-1]:v.pop()
            self.a=tuple(v)
    def __getitem__(self,i):return self.a[i] if i<len(self.a) else B(0)
    def __bool__(self):return bool(self.a)
    def __eq__(self,b):return self.a==Poly(b).a
    def degree(self):return len(self.a)-1 if self.a else -1
    def __add__(self,b):
        q=Poly(b)
        return Poly(self[i]+q[i] for i in range(max(len(self.a),len(q.a))))
    __radd__=__add__
    def __neg__(self):return Poly(-u for u in self.a)
    def __sub__(self,b):return self+-Poly(b)
    def __rsub__(self,b):return Poly(b)+-self
    def __mul__(self,b):
        q=Poly(b)
        if not self.a or not q.a:return Poly()
        v=[B(0)]*(len(self.a)+len(q.a)-1)
        for i,x in enumerate(self.a):
            for j,y in enumerate(q.a):v[i+j]+=x*y
        return Poly(v)
    __rmul__=__mul__
    def __pow__(self,n):
        assert n>=0
        v=Poly(1)
        for _ in range(n):v=v*self
        return v
    def __call__(self,x):
        v=B(0)
        for a in reversed(self.a):v=v*x+a
        return v
    def rem(self,q):
        z=self
        inv=q.a[-1].inverse()
        while z and z.degree()>=q.degree():
            n=z.degree()-q.degree()
            z=z-Poly((0,)*n+(z.a[-1]*inv,))*q
        return z
