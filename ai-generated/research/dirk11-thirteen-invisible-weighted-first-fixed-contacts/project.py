"""Exact ordinary projections for the three fixed first-ghost clock contacts."""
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
A.add_argument('--mode',choices=['fifth','origin','terminal'],required=True)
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
Z=Base(pol([0,1]))
hc=[cp(Hp.nth(i),Base,[z],[Z]) for i in range(5)]
hc=[h/hc[-1] for h in hc]
Ord=Ext(hc[:4],Base); E=Ord.c; a=Ord.gen()
s2=E(hc[3])+a; s1=E(hc[2])+a*s2; s0=E(hc[1])+a*s1
assert E(hc[0])==-a*s0
Sh=[s0,s1,s2,E(1)]
tick(('ordinary hull',dims(a),dims(s0)))

P=Ext([-9*s0,(6*s1-9*s0)/2,(s1-3*s2-s0)/2],E); F=P.c; p=P.gen()
L=p*p*(F(s2)-p)-(p+6)*F(s0)
D0=12*L
R0=10*(2*p+3)
bm=-p*(p+6)*F(s0);bl=3*L-p**3
cm=-2*p*bm
cl=(8*p+6)*bm-2*p*bl+p*D0
cq=(8*p+6)*bl-p*D0
# f = Ctilde (Btilde + D0 (X-1)) - R0 (X-1) Btilde^2.
c0=cm*(bm-D0)+R0*bm*bm
c1=cm*(bl+D0)+cl*(bm-D0)-R0*(bm*bm-2*bm*bl)
c2=cl*(bl+D0)+cq*(bm-D0)-R0*(2*bm*bl-bl*bl)
c3=cq*(bl+D0)-R0*bl*bl
cf=[c0,c1,c2,c3]
if args.mode=='fifth':
    d=ev(cf,F(a),F)
    N=norm(d,2)
elif args.mode=='origin':
    # Cleared evaluation at the actual forward origin number X=1/z.
    d=ev(list(reversed(cf)),F(E(Z)),F)
    N=norm(d,2)
else:
    d=3*(p+3)*(p+6)*F(s0)-4*p*p*(F(s2)-p)
    N=norm(d,2)
tick(('clock contact norm exact degrees',dims(N)))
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
nn=layer("numerator",N.n); dd=layer("denominator",N.d)
if args.exact:
    assert (dims(N),nn,dd)=={
        'terminal':((72,108),[(4,3),(60,1)],[(1,48),(4,15)]),
        'origin':((168,228),[(4,6),(144,1)],[(1,96),(4,33)]),
        'fifth':((204,300),[(4,6),(180,1)],[(1,132),(4,42)]),
    }[args.mode]
jc0=66*z**4-144*z**3+108*z**2-32*z+3
jc1=66*z**4-120*z**3+72*z**2-16*z+1
wr=(S.diff(J5(z),z)*J4(z)-S.diff(J4(z),z)*J5(z))/2
bf=S.Poly(z*(z-1)*J4(z)*jc0*jc1*wr,z,domain=S.QQ)
bf=pol([bf.nth(i) for i in range(bf.degree()+1)])
num=sf(N.n); num//=num.gcd(bf)
assert sf(N.d).gcd(bf).degree()==sf(N.d).degree()
ff=layer("physical",num)
if args.exact:
    e={'terminal':3,'origin':6,'fifth':6}[args.mode]
    q=pol([S.Poly(jc0,z).nth(i) for i in range(5)])
    assert N.n.gcd(q**e).degree()==4*e
    assert ff==[({'terminal':60,'origin':144,'fifth':180}[args.mode],1)]
