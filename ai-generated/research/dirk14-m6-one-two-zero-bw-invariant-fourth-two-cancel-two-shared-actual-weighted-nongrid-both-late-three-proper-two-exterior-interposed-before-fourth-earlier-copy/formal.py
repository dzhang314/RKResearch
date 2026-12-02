
from flint import fmpq_mpoly_ctx
from itertools import permutations,combinations
from math import prod
from sys import argv
assert argv[1:] in ([],['direct'])
direct=bool(argv[1:])
C=fmpq_mpoly_ctx.get(("a","b","x","u"))
ar,br,xr,ur=C.gens()
class Rat:
    __slots__=('n','d')
    def __init__(self, n=0,d=1):
        if isinstance(n,Rat):
            assert d==1; self.n,self.d=n.n,n.d; return
        n,d=(C.constant(x) if isinstance(x,int) else x for x in (n,d))
        assert d
        if not n:
            self.n,self.d=C.constant(0),C.constant(1);return
        g=n.gcd(d)
        n,d=n//g,d//g
        a=d.leading_coefficient()
        self.n,self.d=n/a,d/a
    def __neg__(self):return Rat(-self.n,self.d)
    def __add__(self,b):
        b=Rat(b)
        return Rat(self.n*b.d+self.d*b.n,self.d*b.d)
    __radd__=__add__
    def __sub__(self,b):return self+-Rat(b)
    def __rsub__(self,b):return Rat(b)+-self
    def __mul__(self,b):
        b=Rat(b);return Rat(self.n*b.n,self.d*b.d)
    __rmul__=__mul__
    def __truediv__(self,b):
        b=Rat(b);return Rat(self.n*b.d,self.d*b.n)
    def __rtruediv__(self,b):return Rat(b)/self
    def __pow__(self,k):return Rat(self.n**k,self.d**k)
    def __eq__(self,b):
        b=Rat(b);return self.n==b.n and self.d==b.d
    def __bool__(self):return bool(self.n)
def poly_hull(nodes):
    a=[Rat(0),Rat(1)]
    for t in nodes:
        b=[Rat(0)]*(len(a)+1)
        for i,w in enumerate(a):
            b[i]-=w*t;b[i+1]+=w
        a=b
    return a
def av(a,x,k=0):
    return sum(w*x**(i+k+1)/(i+k+1) for i,w in enumerate(a))
def row(ts,rhs):
    out=[]
    for t in ts:
        q=poly_hull(tuple(r for r in ts if r!=t))
        out.append(sum(w*v for w,v in zip(q[1:],rhs))/prod(t-r for r in ts if r!=t)/t)
    return tuple(out)
def fit(ts,vs,x):
    return sum(w*prod((x-r)/(t-r) for r in ts if r!=t) for t,w in zip(ts,vs))
def basic(ts,x,U):
    a,b,c=ts
    e=a**3/6
    q4=poly_hull(ts)
    la,lb,lc=(-av(q4,t)/prod(t-r for r in ts if r!=t) for t in ts)
    dd=(x-c)*(U*la*(x-b)+e*lb*(x-a))
    vv=-e*U*lc*(x-a)*(x-b)
    ds=(e*dd,U*dd,vv)
    T=(b**3/6-U)/(a*(b-a));delta=b/2-a*T/b
    L=lambda t:fit((a,b),(3*a*U/2,U*(a+b)+b**3*(b-2*a)/12),t)
    H=lambda t:fit((a,b),(U*a/2,U*delta+e*T),t)
    Y=row(ts,(U*dd*c*c/2,U*(dd*c**3/3+vv),U*dd*c**4/4+vv*L(c)))
    F=sum(v*d for v,d in zip(Y,ds))-vv*dd*H(c)
    K=fit(ts,(U*vv*dd*a*a/2, vv*dd*(U*delta*b+e*T*a),sum(v*d*t for v,d,t in zip(Y,ds,ts))),x)
    g=row(ts,(0,U*vv,vv*L(x)))
    G=K-x*vv*dd*H(x)-sum(v*d*(t-x) for v,d,t in zip(g,ds,ts))
    return F/U,G/(U*(x-a)*(x-b))
for mode in range(3):
    a,b,x,U=map(Rat,(ar,br,xr,ur))
    ts=[a,b];ts.insert(mode,Rat(1))
    f,g=basic(ts,x,U)
    assert f.d.degrees()[2:]==g.d.degrees()[2:]==(0,0)
    f,g=f.n,g.n
    assert f.degrees()[3]==g.degrees()[3]==3 and f.degrees()[2]<=g.degrees()[2]==4
    if not direct:
        R=f.resultant(g,3)
    else:
        def col(a):
            d=a.to_dict()
            return tuple(C.from_dict({(i,j,k,0):v for (i,j,k,t),v in d.items() if t==r})
                         for r in (3,2,1,0))
        rows=[(C.constant(0),)*i+col(a)+(C.constant(0),)*(2-i) for a in (f,g) for i in range(3)]
        t=[C.constant(1)]+[C.constant(0)]*63
        for m in range(1,64):
            ix=[i for i in range(6) if m>>i&1]; k=len(ix)-1
            t[m]=sum((-1)**(k-j)*rows[k][i]*t[m^(1<<i)] for j,i in enumerate(ix))
        R=t[-1]
    assert R.degrees()[2]==24
    sep=prod((xr-t.n)**6 for t in ts)
    qq,rr=divmod(R,sep)
    assert rr.is_zero() and qq.degrees()[2]==6
    print(mode,'exact rational collision division: degree 24 -> 6.',flush=True)

