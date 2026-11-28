def trim(x):
    x=list(x)
    while x and not x[-1]:x.pop()
    return x
def pxadd(x,y,z=1):
    a=[0]*max(len(x),len(y))
    for i,u in enumerate(x):a[i]+=u
    for i,u in enumerate(y):a[i]+=z*u
    return trim(a)
def pxmul(x,y):
    a=[0]*max(0,len(x)+len(y)-1)
    for i,u in enumerate(x):
        for j,v in enumerate(y):a[i+j]+=u*v
    return trim(a)
def pxdiv(x,y):
    x=trim(x); y=trim(y)
    if not y:raise ZeroDivisionError("zero polynomial")
    q=[0]*max(0,len(x)-len(y)+1)
    while len(x)>=len(y):
        j=len(x)-len(y); z=x[-1]/y[-1]; q[j]=z
        for i,t in enumerate(y):x[i+j]-=z*t
        x=trim(x)
    return trim(q),x
class Ext:
    def __init__(self,base,relation,name):
        self.base=base
        self.rel=[base(z) for z in relation]
        self.name=name
        assert self.rel[-1]==1
        self.degree=len(self.rel)-1
    def __call__(self,x):
        if isinstance(x,E) and x.K is self:return x
        return E(self,[self.base(x)])
    def variable(self):return E(self,[self.base(0),self.base(1)])
class E:
    def __init__(self,K,x):
        self.K=K; self.x=tuple(trim(x))
    def wrap(self,x):
        try: return self.K(x)
        except TypeError: return NotImplemented
    def __bool__(self):return bool(self.x)
    def __eq__(self,b):
        b1=self.wrap(b)
        if b1 is NotImplemented:return b==self if isinstance(b,E) else NotImplemented
        return self.x==b1.x
    def __hash__(self):
        if not self.x:return hash(0)
        if len(self.x)==1:return hash(self.x[0])
        return hash(self.x)
    def __add__(self,b):
        original=b
        b=self.wrap(b)
        if b is NotImplemented:return original+self if isinstance(original,E) else NotImplemented
        return E(self.K,pxadd(self.x,b.x))
    __radd__=__add__
    def __neg__(self):return E(self.K,[-z for z in self.x])
    def __sub__(self,b):
        original=b
        b=self.wrap(b)
        if b is NotImplemented:return (-original)+self if isinstance(original,E) else NotImplemented
        return E(self.K,pxadd(self.x,b.x,-1))
    def __rsub__(self,b):return -self+b
    def __mul__(self,b):
        original=b
        b=self.wrap(b)
        if b is NotImplemented:return original*self if isinstance(original,E) else NotImplemented
        K=self.K;x=pxmul(self.x,b.x)
        for j in range(len(x)-1,K.degree-1,-1):
            if x[j]:
                for i in range(K.degree):x[j-K.degree+i]-=K.rel[i]*x[j]
        return E(K,x[:K.degree])
    __rmul__=__mul__
    def inverse(self):
        if not self:raise ZeroDivisionError("zero")
        K=self.K; x=self.K.rel; y=list(self.x);a=[];b=[K.base(1)]
        while y:
            q,d=pxdiv(x,y)
            x,y=y,d
            a,b=b,pxadd(a,pxmul(q,b),-1)
        if len(x)!=1:raise ZeroDivisionError("nonunit in "+K.name)
        a=[z/x[0] for z in a]
        return E(K,pxdiv(a,K.rel)[1])
    def __truediv__(self,b):
        original=b
        b=self.wrap(b)
        if b is NotImplemented:return original.inverse()*self if isinstance(original,E) else NotImplemented
        return self*b.inverse()
    def __rtruediv__(self,b):return self.inverse()*b
    def __pow__(self,k):
        if k<0:return self.inverse()**(-k)
        a=self.K(1);x=self
        while k:
            if k&1:a=a*x
            k//=2
            if k:x=x*x
        return a
    def __repr__(self):
        return "e[" + self.K.name + "; " + str(len(self.x)) + "]"
