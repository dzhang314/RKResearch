"""Rank-36 inverse-free ordinary norm for the literal three-before-fifth branch."""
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
A.add_argument('--det-only', choices=['mixed','clock','both'], default='both')
A.add_argument('--small-table', type=int)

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
ds=10*(2*p+3)
bm=-mu;bl=ell
cm=-2*p*bm
cl=(8*p+6)*bm-2*p*bl+p*Hb
cq=(8*p+6)*bl-p*Hb
c0=cm*(bm-Hb)+ds*bm*bm
c1=cm*(bl+Hb)+cl*(bm-Hb)-ds*(bm*bm-2*bm*bl)
c2=cl*(bl+Hb)+cq*(bm-Hb)-ds*(2*bm*bl-bl*bl)
c3=cq*(bl+Hb)-ds*bl*bl
K0coeff=[F(s0),F(s1),F(s2),F(1)]

# Common power matrix. Use complementary 2x2 minors to deflate
# the common adjugate determinant from every paid two-sample wedge.
TA=Ext(ts(s0,s1,s2,F),F); C=TA.c; u=TA.gen()
sp=ev(K0coeff,u,C)
pi=u*(C(D)*u*u+C(p*D)*u+C(p*p))
pg=C(b)*pi+C(D*p**3)*sp
mm=list(zip(*[(pg*u**i).v for i in range(4)]))
ad=[(-1)**i*det([[a for j,a in enumerate(row) if j!=i] for row in mm[1:]]) for i in range(4)]
Adj=TA(ad)
hc4=hpv(u,C,F(E(Z)))
kc4=-rprim(u,C)
od=-(kc4+jprim(u,C))
mp=u**6*C(D)/6+u**5*C(p*D)/5+u**4*C(p*p)/4
ah0=(hc4*Adj).v
from itertools import combinations
pairs=list(combinations(range(4),2))
other={ij:tuple(i for i in range(4) if i not in ij) for ij in pairs}
cm={}
for ij in pairs:
    u0,u1=other[ij]
    for kl in pairs:
        v0,v1=other[kl]
        cm[ij,kl]=(-1)**(sum(ij)+sum(kl))*(mm[v0][u0]*mm[v1][u1]-mm[v0][u1]*mm[v1][u0])
def wedge(A,B):
    w=[[F(0) for j in range(4)] for i in range(4)]
    v={ij:A[ij[0]]*B[ij[1]]-A[ij[1]]*B[ij[0]] for ij in pairs}
    for ij in pairs:
        i,j=ij; w[i][j]=sum(v[kl]*cm[ij,kl] for kl in pairs);w[j][i]=-w[i][j]
    return w
wG=wedge(hc4.v,od.v)
wM=wedge(mp.v,hc4.v)
wK=wedge(kc4.v,hc4.v)
if args.sample is not None:
    DG=dot(ad,mm[0])
    assert pg*Adj==C(DG)
    for aa,bb,w in [(hc4,od,wG),(mp,hc4,wM),(kc4,hc4,wK)]:
        av=(aa*Adj).v;bv=(bb*Adj).v
        assert all(DG*w[i][j]==av[i]*bv[j]-bv[i]*av[j] for i,j in pairs)
    assert (kc4*Adj).v[3]==0
vp=[F(0),p*p,p*D,D]
def iv(n):return sum(vp[k]*F(powers[k+n+2])/((k+n+1)*(k+n+2)) for k in range(1,4))
q0=-b*iv(2)+D*p**3*F(vR)
q1=b*iv(1)-D*p**3*F(vR)
q2=-b*iv(0)+D*p**3*F(vR)
tick(('four-sample coefficient and complementary minors ready',dims(ah0[-1]),dims(wG[0][3])))

# Linear coefficient of I²Pi and I³Pi.
Pi=[F(0),p*p,p*D,D]
ip2=sum(C(Pi[k])*u**(k+2)/((k+1)*(k+2)) for k in range(1,4))
ip3=sum(C(Pi[k])*u**(k+3)/((k+1)*(k+2)*(k+3)) for k in range(1,4))
LT=lambda x,k: [(-1)**(i+3)*det(x[:i]+x[i+1:]) for i in range(4)]
lL=LT(list(zip(hc4.v,od.v,((u-1)*ip2-2*ip3).v)),F)
lV=LT(list(zip(hc4.v,od.v,ip3.v)),F)
# Ltilde(q) = Bhat(r) det[Hc,delta,(X-1)I²Pi-2I³Pi,Wγ·q]
#            - H(r-1) det[Hc,delta,I³Pi,Wγ·q].
lk=[dot(lL,rr) for rr in zip(*mm)]
lv=[dot(lV,rr) for rr in zip(*mm)]
tick(('ordinary compact marked functional ready',dims(lk[0]),dims(lv[0])))

# Let y=c3*r. The first ghost's monic polynomial uses no generic inverse.
RC=Ext([c0*c3**2,c1*c3,c2],F); R=RC.c; y=RC.gen(); h=R(c3)
def ev_h(v,cap):
    assert len(v) <= cap+1
    return sum(R(a)*y**i*h**(cap-i) for i,a in enumerate(v))
ar=ev_h(ah0,3)
br=ev_h([bm,bl],1)
W=[ev_h([wG[i][j] for i in range(4)],3) for j in range(4)]
Gc=W[3]
mw=ev_h([wM[i][3] for i in range(3)],2)
kw=ev_h([wK[i][3] for i in range(3)],2)
Uc=R(Hb)*(h*ar+R(b)*h*h*mw+R(D*p**3)*(y*y-h*h)*kw)-y*y*h*br*R(ah0[3])
E0=R(Hb)*Gc*(h*R(q0)+y*R(q1))-R(vD)*Uc
E1=R(Hb)*Gc*(h*R(q1)+y*R(q2))
Q0=h*h*W[1]+h*y*W[2]+y*y*W[3]
Q1=h*h*W[2]+h*y*W[3]
Q2=h*h*W[3]
Ls=[br*R(lk[j])-R(Hb)*(y-h)*R(lv[j]) for j in range(4)]
V=h*Ls[1]-y*Ls[0]
U=h*Ls[2]-y*Ls[1]

# Each relation holds at the same full tuple, not just some projected fibre.
# Mixed gate has actual r degree at most 6; clock gate at most 9.
Rs={}
if args.det_only in ('mixed','both'):
    Rs['mixed']=V*E0+U*E1
if args.det_only in ('clock','both'):
    Rs['clock']=Q0*V*V+Q1*U*V+Q2*U*U
if args.sample is not None:
    # Independently construct actual ordinary cofactor columns in the nested algebra.
    h.inv()
    r=y/h
    R4=Ext([R(j) for j in ts(s0,s1,s2,F)],R)
    C4=R4.c; j=R4.gen()
    lift=lambda p:R4([R(v) for v in p.v])
    hh=lift(hc4); dd=lift(od); pp=lift(pg)
    m0=lift((u-1)*ip2-2*ip3);m1=lift(ip3)
    ww=(R(bl)*r+R(bm))
    m=C4(ww)*m0-C4(R(Hb)*(r-1))*m1
    def direct(jv):
        return det(list(zip(hh.v,dd.v,m.v,(pp*jv).v)))
    assert V==h*h*direct(j-C4(r))
    assert U==h*h*direct(j*(j-C4(r)))
    # Raw product of the old affine quadratic and new linear projections gives cross check.
    # On a genuine clock quotient pair, interchanging homogeneous presentations
    # merely multiplies each same residual by its proved cap power.
    assert Q0==(W[1]+r*W[2]+r*r*W[3])*h*h
    assert Q1==(W[2]+r*W[3])*h*h
    assert (R(Hb)*Gc*(h*R(q1)+y*R(q2)))==E1
tick(('cleared compact marked r residues',[(tag,dims(vv)) for tag,vv in Rs.items()]))
Ns={}
for tag,vv in Rs.items():
    n0=norm(vv,3)
    Ns[tag]=n0
    tick(('compact '+tag+' exact outer norm degrees',dims(n0)))
    if args.sample is not None:
        print(tag+' norm nonzero in full tower sample:',n0.n!=0,flush=True)
        if not args.exact:
            print(tag+' residue:',list(map(int,n0.n.coeffs())),flush=True)
if args.sample is not None:raise SystemExit(0)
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
jc0=66*z**4-144*z**3+108*z**2-32*z+3
jc1=66*z**4-120*z**3+72*z**2-16*z+1
wr=(S.diff(J5(z),z)*J4(z)-S.diff(J4(z),z)*J5(z))/2
bf=S.Poly(z*(z-1)*J4(z)*jc0*jc1*wr,z,domain=S.QQ)
bf=pol([bf.nth(i) for i in range(bf.degree()+1)])
ret=[]
for tag,N in Ns.items():
    print(tag,"nonzero",bool(N.n),"degrees",N.n.degree(),N.d.degree(),flush=True)
    # Reduce only the fixed known impossible endpoint/contact factors.
    num=sf(N.n); num//=num.gcd(bf)
    assert sf(N.d).gcd(bf).degree()==sf(N.d).degree()
    ret.append(num)
    if args.det_only!='both':layer(tag+"-physical",num)
if len(ret)==2:
    layer("joint-physical",ret[0].gcd(ret[1]))
