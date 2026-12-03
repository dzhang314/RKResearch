"""Independent stdlib nested polynomials over exact rational functions."""
from fractions import Fraction as F
from constants import receipt

def trim(a):
    a=list(a)
    while a and not a[-1]:
        a.pop()
    return a

def add(a,b):
    z=[0]*max(len(a),len(b))
    for i,c in enumerate(a):
        z[i]+=c
    for i,c in enumerate(b):
        z[i]+=c
    return trim(z)

def scale(a,c):
    return trim([k*c for k in a]) if c else []

def sub(a,b):
    return add(a,scale(b,-1))

def mul(a,b):
    if not a or not b:
        return []
    z=[0]*(len(a)+len(b)-1)
    for i,v in enumerate(a):
        for j,w in enumerate(b):
            z[i+j]+=v*w
    return trim(z)

def numdiv(a,b):
    return F(a,b) if isinstance(a,int) and isinstance(b,int) else a/b

def divide(a,b):
    assert b
    a=trim(a)
    z=[0]*max(0,len(a)-len(b)+1)
    while len(a)>=len(b):
        i=len(a)-len(b)
        c=numdiv(a[-1],b[-1])
        z[i]=c
        for j,v in enumerate(b):
            a[i+j]-=c*v
        a=trim(a)
    return trim(z),a

def exact(a,b):
    z,r=divide(a,b)
    assert not r
    return z

def monic(a):
    return scale(a,numdiv(1,a[-1])) if a else []

def gcd(a,b):
    while b:
        a,b=b,divide(a,b)[1]
    return monic(a)

def egcd(a,b):
    s,t=[1],[]
    while b:
        q,r=divide(a,b)
        a,b,s,t=b,r,t,sub(s,mul(q,t))
    fac=numdiv(1,a[-1])
    return scale(a,fac),scale(s,fac)

def evaluate(a,x):
    v=0
    for c in reversed(a):
        v=v*x+c
    return v

def I(a):
    return [0]+[numdiv(c,i+1) for i,c in enumerate(a)] if a else []

def get(a,i):
    return a[i] if 0<=i<len(a) else 0

class RatX:
    """Reduced fractions over Q[X] (for independent global degree checking)."""
    def __init__(self,n=0,d=(1,)):
        n=trim([F(v) for v in n] if isinstance(n,(list,tuple)) else [F(n)])
        d=trim([F(v) for v in d])
        assert d
        a=gcd(n,d)
        n,d=exact(n,a),exact(d,a)
        k=1/d[-1]
        self.n=scale(n,k)
        self.d=scale(d,k)
    def __bool__(self):
        return bool(self.n)
    def __neg__(self):
        return RatX(scale(self.n,-1),self.d)
    def __add__(self,b):
        if not isinstance(b,RatX):
            b=RatX(b)
        return RatX(add(mul(self.n,b.d),mul(self.d,b.n)),mul(self.d,b.d))
    __radd__=__add__
    def __sub__(self,b):
        return self+-b
    def __rsub__(self,b):
        return -self+b
    def __mul__(self,b):
        if not isinstance(b,RatX):
            b=RatX(b)
        return RatX(mul(self.n,b.n),mul(self.d,b.d))
    __rmul__=__mul__
    def __truediv__(self,b):
        if not isinstance(b,RatX):
            b=RatX(b)
        assert b
        return RatX(mul(self.n,b.d),mul(self.d,b.n))
    def __rtruediv__(self,b):
        return RatX(b)/self
    def __pow__(self,n):
        assert n>=0
        a=RatX(1)
        for _ in range(n):
            a=a*self
        return a

def wmul(a,b):
    z=[[] for _ in range(len(a)+len(b)-1)]
    for i,v in enumerate(a):
        for j,w in enumerate(b):
            z[i+j]=add(z[i+j],mul(v,w))
    return z

def cmp(a,b):
    assert not(a-b)

def same_u(a,b):
    c=exact(a,b)
    assert len(c)==1 and c[0].d==[1] and len(c[0].n)==1

def res22(q,v):
    c0=sub(mul(q[2],v[0]),mul(q[0],v[2]))
    c1=sub(mul(q[2],v[1]),mul(q[1],v[2]))
    c2=sub(mul(q[1],v[0]),mul(q[0],v[1]))
    return sub(mul(c0,c0),mul(c1,c2))

def check_poly_eq(a,b):
    assert not sub(a,b)

def main():
    x=RatX((0,1))
    q=x*x-4*x+1
    d=5*x*x-14*x+5
    m=(x-2)*(2*x-1)
    y=-x*(x+1)/q
    ly=[x*(x+1),q]
    p3=[0,x,-x-1,1]
    p4=mul([-y,1],p3)
    L=I(p3); K=I([0]+p4)
    phi0=-x*(x+1)/(5*m)
    slope=6*(1-x)**2/(5*m)
    mu=q/(10*m)
    alp=[phi0-y,slope]
    px=phi0+slope*x
    ax=px-y
    u=[0,1]
    p1=[-1,1]; py=[-y,1]; pxu=[-x,1]
    c1=scale(mul(pxu,py),1/((1-x)*(1-y)))
    cx=scale(mul(p1,py),1/((x-1)*(x-y)))
    cy=scale(mul(p1,pxu),1/((y-1)*(y-x)))
    psi=add(add(scale(c1,evaluate(K,1)/evaluate(L,1)),
                scale(cx,evaluate(K,x)/evaluate(L,x))),
            scale(cy,evaluate(K,y)/evaluate(L,y)))
    Dh=mul(cx,[evaluate(K,x)/evaluate(L,x),-ax])
    de=[[0,mu],alp]
    je=[[px,-1-mu],[x*slope,-slope]]
    n=[scale(L,-1),p4]
    base=[sub(add(K,mul(n[0],psi)),mul(mul(u,p4),de[0])),
          sub(mul(n[1],psi),mul(mul(u,p4),de[1]))]
    a0=wmul(je,base)
    a1=wmul(de,de)
    S=scale(mul(u,pxu),(x-1)*(x-y))
    V=[add(scale(a,ax),mul(S,mul(Dh,b))) for a,b in zip(a0,a1)]
    V=[exact(scale(v,250*(x-2)**3*(2*x-1)**2*q**4*d),scale(mul(mul(u,p1),mul(pxu,ly)),-x)) for v in V]
    Q=[scale([0,mu],10*m*q),scale(add(alp,[y,mu-1]),10*m*q),scale(alp,10*m*q)]
    for W,degree in ((Q,4),(V,14)):
        assert all(not isinstance(c,RatX) or c.d==[1] for row in W for c in row)
        assert max(len(c.n)-1 for row in W for c in row if isinstance(c,RatX)) == degree
    assert [max(map(len,W))-1 for W in (Q,V)]==[1,3]

    a=x**4-11*x**3+38*x*x-43*x+3
    b=4*x**4-18*x**3+12*x*x+24*x-10
    g0=x*x-3*x+1; r3=x**3-4*x*x+6*x-5
    c0=3*x**3-18*x*x+28*x-5
    k4=x**4-5*x**3+10*x*x-19*x+25
    h5=7*x**5-68*x**4+223*x**3-281*x*x+100*x-5
    assert gcd(a.n,b.n)==[1]
    cmp(a,(x-3)*(x**3-8*x*x+14*x-1))
    ab=[b,a]
    same_u(res22(Q,V),scale(mul([0,0,1],mul(mul(ly,ly),mul(ab,ab))),
                            x**4*m*m*(x-1)**4*q**6))

    u0=-b/a
    w1=[-2*x**3+13*x*x-22*x+5,3*r3]
    w2=[-x**4+7*x**3-14*x*x+7*x-1,5*x**4-32*x**3+60*x*x-31*x+4]
    q0=[evaluate(f,u0) for f in Q]
    v0=[evaluate(f,u0) for f in V]
    check_poly_eq(q0,scale(mul(w1,w2),-2*(x+1)/a))
    reduced=exact(scale(v0,a**3/(x+1)**2),w1)
    assert len(reduced)==2 and all(k.d==[1] for k in reduced)
    r=reduced[1]*w2[0]-reduced[0]*w2[1]
    f=a*x*(x-2)**3*(x-1)**4*q**2*g0**2*h5
    same_u([r],[f])
    cmp(w1[1]*w2[0]-w1[0]*w2[1],q*h5)
    assert gcd(w2[0].n,w2[1].n)==[1]
    cmp(u0,-2*(x+1)*(2*x-5)*g0/a)

    w0=(2*x-5)*q/(3*r3)
    assert not evaluate(w1,w0)
    dv=evaluate([evaluate(p,u0) for p in de],w0)
    jv=evaluate([evaluate(p,u0) for p in je],w0)
    nv=evaluate([evaluate(p,u0) for p in n],w0)
    m0=dv*dv*u0*(u0-x)*(x-1)*(x-y)
    cmp(ax,3*x*r3/(5*(x-2)*q))
    cmp(u0-y,-(x-2)*(x-1)*(x+1)*c0/(a*q))
    cmp(jv,d*k4/(5*(x-2)*a))
    cmp(dv,-(x+1)*(2*x-5)*c0/(5*(x-2)*a))
    cmp(nv,2*(x-2)*(x+1)**2*(2*x-5)**3*(2*x-1)*g0*(x*x-2*x-1)*r3/(3*(x-3)*a**3))
    cmp(-m0/(nv*ax*jv),-(x-3)*(x-2)*(x-1)**3*(x+1)*c0**2/((2*x-1)*(x*x-2*x-1)*d*r3*k4))
    receipt()

if __name__=="__main__":
    main()
