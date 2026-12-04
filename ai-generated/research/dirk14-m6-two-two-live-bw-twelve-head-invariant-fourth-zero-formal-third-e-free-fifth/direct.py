from fixed import *
def trim(c):
    c=list(c)
    while c and not c[-1]:c.pop()
    return c
def rr(a,b):
    a=[x%P for x in a];b=[y%P for y in b]
    if not b:raise ZeroDivisionError
    k=pow(b[-1],-1,P)
    for j in range(len(a)-len(b),-1,-1):
        d=a[j+len(b)-1]*k%P
        for i,x in enumerate(b):a[i+j]=(a[i+j]-d*x)%P
    return trim(a)
def gcdq(a,b):
    while b:a,b=b,rr(a,b)
    return a
def mul(a,b):
    if not a or not b:return []
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):c[i+j]=c[i+j]+x*y
    return trim(c)
class Field:
    def __init__(self,f):self.f=list(f);self.n=len(f)-1
    def __call__(self,a):
        if isinstance(a,E):assert a.K is self;return a
        return E(self,[a] if isinstance(a,int) else a)
    def gen(self):return self([0,1])
class E:
    def __init__(self,K,a):
        self.K=K;b=rr(a,K.f);self.a=tuple(b+[0]*(K.n-len(b)))
    def __bool__(self):return any(self.a)
    def __eq__(self,b):return self.a==self.K(b).a
    def __add__(self,b):return self.K([x+y for x,y in zip(self.a,self.K(b).a)])
    __radd__=__add__
    def __neg__(self):return self.K([-x for x in self.a])
    def __sub__(self,b):return self+-self.K(b)
    def __rsub__(self,b):return self.K(b)+-self
    def __mul__(self,b):
        b=self.K(b)
        return self.K(mul(self.a,b.a))
    __rmul__=__mul__
    def __pow__(self,n):
        a=self;r=self.K(1)
        while n:
            if n&1:r=r*a
            n//=2
            if n:a=a*a
        return r
    def __truediv__(self,b):
        if isinstance(b,int):return self*pow(b%P,-1,P)
        b=self.K(b);assert b
        return self*(b**(P**self.K.n-2))
    def __rtruediv__(self,b):return self.K(b)/self
def add(a,b):
    return trim([(a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0) for i in range(max(len(a),len(b)))])
def scale(a,x):return trim([c*x for c in a])
def sub(a,b):return add(a,scale(b,-1))
def div(a,b):
    assert b
    a=list(a); z=0*b[0]
    res=[z]*max(0,len(a)-len(b)+1)
    for j in reversed(range(len(res))):
        res[j]=a[j+len(b)-1]/b[-1]
        for i,x in enumerate(b):a[i+j]=a[i+j]-res[j]*x
    return trim(res),trim(a)
def inv(a,b):
    i=b[0].K(1)
    r=[i];s=[]
    while b:
        q,c=div(a,b);a,b=b,c;r,s=s,sub(r,mul(q,s))
    assert len(a)==1 and a[0]
    return scale(r,i/a[0])
def inte(a):return [0*a[0]]+[v/(1+j) for j,v in enumerate(a)]

def data(K,A):
    one=K(1);z=K(0);A=K(A)
    q=[3*A*A/10,-6*A/5,one]
    L=[z,z,3*A*A/20,-2*A/5,one/4]
    H=[4*ev(P0,A)/A**4,-4*ev(P1,A)/(3*A**5)]
    F,r=div([K(v) for v in D],[-A,one]);assert not r
    W,r=div(sub(mul(L,H),F),q);assert not r
    E=sub(add(mul([-7*A,8*one],mul(W,W)),scale(mul(mul([z,A*A,-2*A,one],W),H),2)),
          mul([z,z,z,A*A,-2*A,one],mul(H,H)))
    return A,L,H,F,q,E

def sylvester(A,B):
    assert len(A)==7 and len(B)==8
    z=0*A[0]; M=[]
    for p,c in ((A,7),(B,6)):
        for i in range(c):M.append([z]*i+p+[z]*(13-i-len(p)))
    d=z+1
    for i in range(13):
        k=next((j for j in range(i,13) if M[j][i]),None)
        assert k is not None
        if k!=i:M[i],M[k]=M[k],M[i];d=-d
        v=M[i][i];d=d*v
        fact=(z+1)/v
        for j in range(i+1,13):
            if M[j][i]:
                f=M[j][i]*fact
                for h in range(i+1,13):M[j][h]=M[j][h]-f*M[i][h]
    assert d

def test(A0,f):
    K=Field(f);u=K.gen();one=K(1);z=K(0)
    A,L,H,F,q,_E=data(K,A0)
    p4=mul([z,-A,one],q);p5=mul([-u,one],p4)
    assert all((u,u-A,ev(q,u),ev(H,u),ev(F,u),ev(p4,u)))
    b=-ev(F,u)/ev(H,u);s=ev(L,u)+b
    assert s and s+ev(p4,u)
    omega=s/ev(p4,u);delta=(u-A)*s/(s+ev(p4,u))
    J=sub(mul(L,H),F)
    alpha=[-7*A/5,8*one/5]
    J4=sub(mul(inte(p4),H),mul(alpha,F))
    j=inte(p5)
    q2=div(mul(j,inv(L,q)),q)[1]
    chi=add(q2,scale(q,(ev(j,u)*ev(H,u)/ev(F,u)-ev(q2,u))/ev(q,u)))
    E=sub(mul(j,H),mul(chi,F))
    assert ev(E,A) and chi[0]
    D3=sub(mul(mul(sub(mul([-A,one],J),scale(J4,1+omega)),H),p5),
           mul(E,sub(J,scale(mul(p4,H),omega))))
    D4=sub(sub(mul(mul([-u-delta,one],sub(mul(J4,p5),mul(E,p4))),H),mul(E,J4)),
           scale(mul(mul(mul(q,F),H),p5),delta**2*u*(u-A)/b))
    d=mul(mul(q,q),[u*u,-2*u,one])
    U,r=div(D3,d);V,s=div(D4,d)
    assert not r and not s
    sylvester(U,V)

def check(poly,fs):
    p=trim([x%P for x in poly]);assert len(p)==len(poly)
    prod=[p[-1]]
    for f in fs:
        K=Field(f);x=K.gen()
        for j in range(1,K.n//2+1):
            assert len(gcdq(f,trim((x**(P**j)-x).a)))==1
        assert x**(P**K.n)==x
        prod=mul(prod,f)
    assert len(set(map(tuple,fs)))==len(fs)
    assert trim([x%P for x in prod])==p

check(D,[[(-a)%P,1] for a in FAC])
for A,fs in FAC.items():
    K=Field([0,1]);coeff=[c.a[0] for c in data(K,A)[-1]]
    assert len(coeff)==8
    check(coeff,fs)
    for f in fs:test(A,f)
show()
