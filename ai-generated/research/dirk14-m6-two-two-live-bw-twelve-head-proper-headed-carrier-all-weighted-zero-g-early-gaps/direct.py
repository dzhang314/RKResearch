from data import *

def trim(c):
    c=[a%P for a in c]
    while c and c[-1]==0:c.pop()
    return c

def rem(a,b):
    a=trim(a); b=trim(b); k=pow(b[-1],-1,P)
    for i in range(len(a)-len(b),-1,-1):
        q=a[i+len(b)-1]*k%P
        for j,v in enumerate(b):a[i+j]=(a[i+j]-q*v)%P
    return trim(a)

def gcd(a,b):
    while b:a,b=b,rem(a,b)
    return a

class Field:
    def __init__(self,f):
        self.f=tuple(f); self.n=len(f)-1
    def __call__(self,c):
        return E(self,[c] if isinstance(c,int) else c)
    def gen(self):
        return self([0,1])

class E:
    def __init__(self,K,c):
        self.K=K
        u=rem(c,K.f)
        self.c=tuple(u+[0]*(K.n-len(u)))
    def __bool__(self):return any(self.c)
    def __eq__(self,o):
        return self.c==self.cast(o).c
    def cast(self,o):
        if isinstance(o,int):return self.K(o)
        assert isinstance(o,E) and o.K is self.K
        return o
    def __add__(self,o):
        if isinstance(o,int):
            c=list(self.c);c[0]=(c[0]+o)%P
            y=object.__new__(E);y.K=self.K;y.c=tuple(c)
            return y
        return self.K([x+y for x,y in zip(self.c,self.cast(o).c)])
    __radd__=__add__
    def __neg__(self):return self.K([-x for x in self.c])
    def __sub__(self,o):return self+-self.cast(o)
    def __rsub__(self,o):return self.cast(o)+-self
    def __mul__(self,o):
        if isinstance(o,int):return self.K([o*x for x in self.c])
        return self.K(mul(self.c,self.cast(o).c))
    __rmul__=__mul__
    def __pow__(self,n):
        assert n>=0
        a=self; r=self.K(1)
        while n:
            if n&1:r=r*a
            n//=2
            if n:a=a*a
        return r
    def __truediv__(self,o):
        if isinstance(o,int):return self*pow(o%P,-1,P)
        o=self.cast(o);assert o
        return self*(o**(P**self.K.n-2))
    def __rtruediv__(self,o):return self.cast(o)/self

def sylvester(A,B):
    O=0*A[0]
    mat=[]
    for p in (A,B):
        for i in range(5):
            mat.append([O]*i+p+[O]*(4-i))
    # Independent exact padded determinant, not a coprimality calculation.
    ans=O+1
    for j in range(10):
        k=next((k for k in range(j,10) if mat[k][j]),None)
        assert k is not None
        if k!=j:mat[j],mat[k]=mat[k],mat[j];ans=-ans
        a=mat[j][j]; ans=ans*a
        inv=(O+1)/a
        for k in range(j+1,10):
            if mat[k][j]:
                r=mat[k][j]*inv
                for h in range(j+1,10):mat[k][h]=mat[k][h]-r*mat[j][h]
    assert ans!=0

def compare(poly,factors):
    p=trim(poly); assert len(poly)==len(p)
    prod=[p[-1]]
    assert len({tuple(f) for f in factors})==len(factors)
    for f in factors:
        K=Field(f); x=K.gen()
        for j in range(1,K.n//2+1):
            d=x**(P**j)-x
            assert len(gcd(f,trim(d.c)))==1
        assert x**(P**K.n)==x
        prod=mul(prod,f)
    assert trim(prod)==p

assert all(P%j!=0 for j in range(2,12))
poly12_identity()
compare(DCO,[[(-a)%P,1] for a in AR])
compare(H3,[[(-x)%P,1] for x,_ in RAW14])
for x,fs in RAW14:
    compare(quadratic(x),fs)
    for f in fs:
        K=Field(f);search_at(K,nodes14(K,x,K.gen()),sylvester)
compare(RCO,RAW13)
for f in RAW13:
    K=Field(f);search_at(K,nodes13(K,K.gen()),sylvester)
show()
