"""Rank-12 inverse-free clock projection for the K3 affine slope loss."""
from fractions import Fraction
from flint import nmod_poly, fmpq_poly, fmpq
import sympy as S
import argparse
from hashlib import sha256
from pathlib import Path
from runpy import run_path
A=argparse.ArgumentParser()
A.add_argument('--prime',type=int,help='formal residue-field diagnostic; exact by default')
A.add_argument('--exact',action='store_true')
A.add_argument('--output',type=Path)
A.add_argument('--sample',type=int)
args=A.parse_args()
if args.prime is None:args.exact=True
def det(M):
    if len(M)==1:return M[0][0]
    return sum((-1)**j*e*det([[v for k,v in enumerate(row) if k!=j] for row in M[1:]])
               for j,e in enumerate(M[0]))

def Ext(conf,base):
    n=len(conf)
    class E:
        def __init__(self,v):self.v=v
        @staticmethod
        def c(t):return t if isinstance(t,E) else E([base(t)]+[base(0)]*(n-1))
        @staticmethod
        def gen():
            if n==1:return E.c(-conf[0])
            return E([base(0),base(1)]+[base(0)]*(n-2))
        def __add__(self,t):return E([a+b for a,b in zip(self.v,E.c(t).v)])
        __radd__=__add__
        def __neg__(self):return E([-a for a in self.v])
        def __sub__(self,t):return self+-E.c(t)
        def __rsub__(self,t):return E.c(t)+-self
        def __mul__(self,t):
            arr=[base(0)]*(2*n-1)
            for i,a in enumerate(self.v):
                for j,b in enumerate(E.c(t).v):arr[i+j]+=a*b
            for i in range(2*n-2,n-1,-1):
                for j in range(n):arr[i-n+j]-=arr[i]*conf[j]
            return E(arr[:n])
        __rmul__=__mul__
        def __pow__(self,k):
            aa=E.c(1);bb=self
            while k:
                if k%2:aa*=bb
                bb*=bb;k//=2
            return aa
        def __eq__(self,b):return self.v==E.c(b).v
        def norm(self):
            M=list(zip(*[(self*E.gen()**j).v for j in range(n)]))
            return det(M)
        def inv(self):
            if n==1:return E.c(self.v[0].inv())
            M=list(zip(*[(self*E.gen()**j).v for j in range(n)]))
            cof=[(-1)**j*det([[v for k,v in enumerate(row) if k!=j] for row in M[1:]]) for j in range(n)]
            d=sum(a*b for a,b in zip(cof,M[0])).inv()
            u=E([c*d for c in cof]);assert self*u==1
            return u
        def __truediv__(self,b):return self*E.c(b).inv()
        def __rtruediv__(self,b):return E.c(b)*self.inv()
    return E

import time
start=time.monotonic()
def tick(s):
    print(round(time.monotonic()-start,3),s,flush=True)
X,z=S.symbols('X z')
J4=lambda s:42*s**4-84*s**3+56*s*s-14*s+1
J5=lambda s:(2*s-1)*(66*s**4-132*s**3+84*s*s-18*s+1)
Hp,Rh=S.div(J5(z*X)*J4(z)-J4(z*X)*J5(z),X-1,X); assert Rh==0
Hp=S.Poly(Hp,X); assert S.expand(Hp.LC()-132*z**5*J4(z))==0
prime=args.prime
def pol(co):
    if args.exact:return fmpq_poly([fmpq(int(Fraction(c).numerator),int(Fraction(c).denominator)) for c in co])
    return nmod_poly([int(Fraction(c).numerator)*pow(int(Fraction(c).denominator),-1,prime)%prime for c in co],prime)
class GuardLedger:
    def __init__(self):
        self.f=pol([1]); self.seen=set()
    def record(self,h):
        if h.degree()<=0:return
        v=str(h) if not args.exact else tuple(map(str,h.coeffs()))
        if v in self.seen:return
        self.seen.add(v)
        hf=h//h.gcd(h.derivative())
        g=self.f.gcd(hf)
        self.f=Base.raw(self.f*(hf//g),pol([1])).n
        l=self.f[self.f.degree()]
        self.f*=1/l if args.exact else pow(int(l),-1,prime)
ledger=GuardLedger()

class Base:
    __slots__=('n','d')
    def __init__(self,t):
        if isinstance(t,Base):self.n=t.n;self.d=t.d
        elif isinstance(t,(nmod_poly,fmpq_poly)):self.n=t;self.d=pol([1])
        else:
            self.n=pol([t]);self.d=pol([1])
    @classmethod
    def raw(cls,n,d):
        assert d
        out=object.__new__(cls)
        if not n:out.n=n;out.d=pol([1]);return out
        if d.degree()==0:
            lead=d[0]; co=(1/lead if args.exact else pow(int(lead),-1,prime))
            out.n=n*co;out.d=pol([1]);return out
        lead=d[d.degree()]
        if lead!=1:
            co=(1/lead if args.exact else pow(int(lead),-1,prime))
            n=n*co;d=d*co
        out.n=n;out.d=d;return out
    @classmethod
    def new(cls,n,d):
        g=n.gcd(d)
        if g.degree()>0:n//=g;d//=g
        return cls.raw(n,d)
    def __add__(self,t):
        b=Base(t)
        if not b.n:return self
        if not self.n:return b
        if self.d==b.d:return Base.new(self.n+b.n,self.d)
        a=self
        if a.d.degree()==0:return Base.raw(a.n*b.d+b.n,b.d)
        if b.d.degree()==0:return Base.raw(a.n+b.n*a.d,a.d)
        g=a.d.gcd(b.d)
        if g.degree()==0:return Base.raw(a.n*b.d+b.n*a.d,a.d*b.d)
        da=a.d//g; db=b.d//g
        n=a.n*db+b.n*da
        h=n.gcd(g)
        if h.degree()==0:return Base.raw(n,a.d*db)
        return Base.raw(n//h,(a.d//h)*db)
    __radd__=__add__
    def __neg__(self):return Base.raw(-self.n,self.d)
    def __sub__(self,t):return self+-Base(t)
    def __rsub__(self,t):return Base(t)+-self
    def __mul__(self,t):
        b=Base(t); a=self
        if not a.n or not b.n:return Base(0)
        if a.d.degree()==0 and b.d.degree()==0:return Base.raw(a.n*b.n,a.d)
        g=a.n.gcd(b.d);h=b.n.gcd(a.d)
        return Base.raw((a.n//g)*(b.n//h),(a.d//h)*(b.d//g))
    __rmul__=__mul__
    def __pow__(self,k):
        return Base.raw(self.n**k,self.d**k)
    def __eq__(self,b):
        b=Base(b);return self.n==b.n and self.d==b.d
    def inv(self):
        assert self.n
        ledger.record(self.n)
        return Base.raw(self.d,self.n)
    def __truediv__(self,b):return self*Base(b).inv()
    def __rtruediv__(self,b):return Base(b)*self.inv()
def ev(co,t,k):
    a=k(co[-1])
    for c in reversed(co[:-1]):a=a*t+k(c)
    return a
def cp(F,k,var,vals):
    pp=S.Poly(F,*var,domain=S.QQ)
    # Cache powers per input, preserving exactly the same polynomial.
    powers=[[v**i for i in range(pp.degree(x)+1)] for x,v in zip(var,vals)] if not pp.is_zero else []
    out=k(0)
    for deg,co in pp.terms():
        if co==0:continue
        e=k(co)
        for j,i in enumerate(deg):
            if i:e*=powers[j][i]
        out+=e
    return out
def dims(x):
    if isinstance(x,Base):return (x.n.degree(),x.d.degree())
    return tuple(max(v) for v in zip(*(dims(t) for t in x.v)))
def norm(e,depth):
    for _ in range(depth):e=e.norm()
    return e
def matadj(A):
    n=len(A)
    return [[(-1)**(i+j)*det([[v for l,v in enumerate(row) if l!=i] for k,row in enumerate(A) if k!=j]) for j in range(n)] for i in range(n)]
def dot(L,w):
    return sum(e*f for e,f in zip(L,w))
Z=Base(pol([0,1] if args.sample is None else [args.sample]))
hc=[cp(Hp.nth(i),Base,[z],[Z]) for i in range(5)]
hc=[h/hc[-1] for h in hc]
Ord=Ext(hc[:4],Base); E=Ord.c; a=Ord.gen()
s2=E(hc[3])+a; s1=E(hc[2])+a*s2; s0=E(hc[1])+a*s1
assert E(hc[0])==-a*s0
Sh=[s0,s1,s2,E(1)]
tick(('ordinary hull',dims(a),dims(s0)))

def ts(t0,t1,t2,k):
    return [-k(t0),k(t0)-k(t1),k(t1)-k(t2),k(t2)-1]
def rprim(X,k):
    return X**5/5+k(s2)*X**4/4+k(s1)*X**3/3+k(s0)*X*X/2
def jprim(X,k):
    return X**6/6+k(s2)*X**5/5+k(s1)*X**4/4+k(s0)*X**3/3
def hpv(X,k,Z):
    t=k(Z)*X
    return X*(42*t**4-84*t**3+56*t*t-14*t+1)

# Pure ordinary cofactor functional, computed before adding the driver.
OA=Ext(ts(s0,s1,s2,E),E); O=OA.c; x=OA.gen()
IR=rprim(x,O); J=jprim(x,O); d=IR-J; Hc=hpv(x,O,E(Z))
AB=list(zip(d.v,Hc.v,(x*Hc).v))
LF=[(-1)**i*det(AB[:i]+AB[i+1:]) for i in range(4)]
def op(m):return dot(LF,m.v)
vR=op((1-x)*IR); vD=op(x*d)
powers=[op(x**j) for j in range(8)]
tick(('ordinary cofactor functional',dims(vR),dims(vD)))

P=Ext([-9*s0,(6*s1-9*s0)/2,(s1-3*s2-s0)/2],E); F=P.c; p=P.gen()
L=p*p*(F(s2)-p)-(p+6)*F(s0)
Hb=12*L
ell=3*L-p**3
mu=p*(p+6)*F(s0)
b=ell-mu
D=p+6
vp=[F(0),p*p,p*D,D]
V3=sum(vp[i]*F(powers[i+3])/((i+1)*(i+2)*(i+3)) for i in range(1,4))
T2=sum(vp[i]*F(powers[i+3]-powers[i+2])/((i+1)*(i+2)) for i in range(1,4))
th=T2-2*V3
c0=6*(p+1)*Hb
c1=(5*p+6)*Hb-(18*p+30)*ell+(12*p+24)*mu
c2=2*p*ell-(7*p+6)*mu-p*Hb
c3=p*mu
Lost=c0*V3**3+c1*th*V3**2+c2*th**2*V3+c3*th**3
tick(('lost affine leader polynomial before outer norm',dims(Lost)))
N=norm(Lost,2)
tick(('K3 lost affine leader exact outer norm degrees',dims(N)))
if args.sample is not None:
    print('K3 lost affine leader sample nonzero:',N.n!=0,flush=True)
    raise SystemExit(0)
def sf(p):return p//p.gcd(p.derivative())
def layer(tag,pp):
    f=sorted((h.degree(),m) for h,m in pp.factor()[1])
    tick((tag,pp.degree(),f))
    c=chr(10).join(map(str,pp.coeffs()))+chr(10)
    print(tag+' coefficients SHA256:',sha256(c.encode()).hexdigest(),flush=True)
    if args.output is not None:
        args.output.mkdir(exist_ok=True,parents=True)
        (args.output/(tag+'.txt')).write_text(c)
    return f
ff=layer("numerator",N.n);fd=layer("denominator",N.d)
if args.exact:
    assert dims(N)==(456,696) and ff==[(4,18),(4,30),(264,1)] and fd==[(1,372),(4,81)]
jc0=66*z**4-144*z**3+108*z**2-32*z+3
jc1=66*z**4-120*z**3+72*z**2-16*z+1
wr=(S.diff(J5(z),z)*J4(z)-S.diff(J4(z),z)*J5(z))/2
bf=S.Poly(z*(z-1)*J4(z)*jc0*jc1*wr,z,domain=S.QQ)
bf=pol([bf.nth(i) for i in range(bf.degree()+1)])
num=sf(N.n); num//=num.gcd(bf)
assert sf(N.d).gcd(bf).degree()==sf(N.d).degree()
fp=layer("physical",num)
if args.exact:
    assert num.degree()==264 and fp==[(264,1)]
    qplus=pol([S.Poly(jc0,z).nth(i) for i in range(5)])
    qminus=pol([S.Poly(jc1,z).nth(i) for i in range(5)])
    jq=pol([S.Poly(J4(z),z).nth(i) for i in range(5)])
    assert N.n.gcd(qplus**30).degree()==120
    assert N.n.gcd(qminus**18).degree()==72
    assert N.d.gcd(pol([0,1])**372*jq**81).degree()==696
