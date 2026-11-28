"""Exact characteristic-zero expansion of the compact two-pre-fourth anchor norm."""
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
A.add_argument('--projection',type=Path,default=Path(__file__).resolve().parent.parent/'dirk11-thirteen-invisible-pointwise-zero-z1-foreign-first-amplitude'/'project.py')
args=A.parse_args()
if args.prime is None:args.exact=True

proj=run_path(str(args.projection))
du,dm,ds2,ds1,ds0=[proj[t] for t in ["ell","mu","s2","s1","s0"]]
F0,F1,Amp=[proj[t] for t in ["F0","F1","amp"]]
ell0,ell1=[S.Poly(F,du,domain=S.QQ[dm,ds2,ds1,ds0]) for F in [F0,F1]]
assert ell0.degree()==3 and ell1.degree()==6
base=S.QQ[dm,ds2,ds1,ds0]
q2,rr0=ell1.pdiv(ell0)
assert rr0.degree()==2 and ell0.LC()**4*ell1==q2*ell0+rr0
cc0,R2=rr0.primitive(); assert S.expand(cc0-dm**2*ds0**6/4608)==0
q1,rr1=ell0.pdiv(R2)
assert rr1.degree()==1 and S.Poly(R2.LC()**2,du,domain=base)*ell0==q1*R2+rr1
cc1,R1=rr1.primitive(); assert S.expand(cc1-dm**2*ds0)==0
print('Small guarded slope PRS recovered (degrees 2,1).',flush=True)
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
O=Ext(Sh[:3],E); k=O.c;x=O.gen()
zz=x*k(E(Z))
IRx=x**4/5+x**3*k(s2)/4+x*x*k(s1)/3+x*k(s0)/2
JRx=x**5/6+x**4*k(s2)/5+x**3*k(s1)/4+x*x*k(s0)/3
H4=42*zz**4-84*zz**3+56*zz*zz-14*zz+1
mat=list(zip((-IRx).v,(-x*IRx).v,H4.v))
det0=det(mat); adj=matadj(mat)
assert det0!=0
Einv=det0.inv()
ep=dot(adj[2],(-JRx).v)*Einv
ob=dot([a+b for a,b in zip(adj[0],adj[1])],(-JRx).v)*Einv
tick(('ordinary 3x3',dims(det0),dims(ep),dims(ob)))
AMP=S.Poly(Amp,dm,domain=S.QQ[ds2,ds1,ds0])
cf=[cp(AMP.nth(i),E,[ds2,ds1,ds0],[s2,s1,s0]) for i in range(4)]
A=Ext([c/cf[-1] for c in cf[:-1]],E); F=A.c; mu=A.gen()
tick(('mu(cubic)',[dims(c/cf[-1]) for c in cf[:-1]]))
R1c=[cp(R1.nth(i),F,[dm,ds2,ds1,ds0],[mu,F(s2),F(s1),F(s0)]) for i in range(2)]
ell=-R1c[0]/R1c[1]; q=mu/ell
lam=F(1)/4-ell
p=lam*(F(s1)*mu-(F(1)/2-ell)*F(s0))/mu**2; u=lam*F(s0)/mu
tick(('driver',dims(ell),dims(q),dims(p),dims(u)))
O2=Ext([F(s0),F(s1),F(s2)],F); w=O2.c; y=O2.gen()
PP=y*y+y*w(p)+w(u)
K0=((-O2([F(e) for e in IRx.v]))/PP).v
r=-K0[1]/K0[2]-q
Br=ell*(r-q); Cr=Br*Br/(1+ell)
assert ev(K0,q,F)==0 and ev(K0,r,F)==0
tick(('K0 and ghost r',[(dims(c)) for c in K0],dims(r)))
Zy=(y*y+w(ell*q*q))/(1+w(ell))*w(ell)*(y-w(q))
Mpx=y**5/6+y**4*w(p)/5+y**3*w(u)/4
T_rhs=(Mpx-Zy*PP).v
nu=dot([F(e) for e in adj[2]],T_rhs)*F(Einv)
vb=dot([F(e1+e2) for e1,e2 in zip(adj[0],adj[1])],T_rhs)*F(Einv)
tick(('marked 3x3',dims(nu),dims(vb)))
Hb=F(42*Z**4-84*Z**3+56*Z**2-14*Z+1)
Rb=F(1+s2+s1+s0)
Ib=F(E(Fraction(1,5))+s2/4+s1/3+s0/2)
Jb=F(E(Fraction(1,6))+s2/5+s1/4+s0/3)
B1=ell*(1-q); K1=sum(K0)
C1=(B1*B1-lam*K1)/(1+ell)
P1=1+p+u; IP1=F(Fraction(1,4))+p/3+u/2; IIP1=F(Fraction(1,20))+p/12+u/6
M1=F(Fraction(1,6))+p/5+u/4
Tgh_B=(1+ell*q*q)/(1+ell)*B1+K1*vb
Cg=K1*(1-F(ob)); Ng=Jb-Ib+F(ep)*Hb
Ug=Ng-Cg*P1; Gg=B1*Ng-Cg*IP1; Jg=C1*Ng-Cg*IIP1
Dg=Ib*Cg+K1*Ng
m_mark=q*q*Gg*Br*Rb*Cg+(r*r-q*q)*(Jg*Rb*Cg-Dg*Gg)+(1-q*q)*Dg*Ug*Br+(M1-nu*Hb)*Br*Rb*Cg**2-Tgh_B*Ng*Br*Rb*Cg
tick(('terminal anchor',dims(m_mark)))
NN=norm(m_mark,2)
tick(('terminal ANCHOR NORM degrees',dims(NN)))
Guard0=ledger.f
def facts(p):return sorted((a.degree(),m) for a,m in p.factor()[1])
def sqf(p):
    return p//p.gcd(p.derivative())
def strip(p,g):
    return p//p.gcd(g)
def out(tag,p):
    tick((tag,p.degree(),facts(p)))
    print(tag+' coefficients SHA256:',sha256((chr(10).join(map(str,p.coeffs()))+chr(10)).encode()).hexdigest(),flush=True)
    if args.output is not None:
        args.output.mkdir(exist_ok=True,parents=True)
        (args.output/(tag+'.txt')).write_text(chr(10).join(map(str,p.coeffs()))+chr(10))

out('anchor-numerator',NN.n); out('anchor-denominator',NN.d)
out('anchor-guard',Guard0)
N0=strip(sqf(NN.n),Guard0)
out('regular-anchor',N0)

# Physical ordinary guards. J5 +/- J4 endpoint contacts and the Wronskian
# are forbidden by the literal distinct proper ordinary quintic.
jc0=66*z**4-144*z**3+108*z**2-32*z+3
jc1=66*z**4-120*z**3+72*z**2-16*z+1
wr=(S.diff(J5(z),z)*J4(z)-S.diff(J4(z),z)*J5(z))/2
assert S.expand(J5(z)+J4(z)-2*z*jc0)==0
assert S.expand(J5(z)-J4(z)-2*(z-1)*jc1)==0
bad_poly=S.Poly(z*(z-1)*J4(z)*jc0*jc1*wr,z,domain=S.QQ)
bad=pol([bad_poly.nth(i) for i in range(bad_poly.degree()+1)])
assert sqf(NN.d).gcd(Guard0).degree()==sqf(NN.d).degree()
Rg=strip(N0,bad); Gg=strip(Guard0,bad)
if args.exact:
    assert dims(NN)==(744,756) and Guard0.degree()==301
    assert facts(N0)==[(1,1),(4,1),(8,1),(24,1),(60,1),(60,1)]
    assert facts(Rg)==[(24,1),(60,1),(60,1)]
    assert facts(Gg)==[(12,1),(12,1),(24,1),(36,1),(40,1),(48,1),(60,1),(60,1)]
out('regular-physical',Rg)
out('exceptional-physical',Gg)
assert Rg.gcd(Gg).degree()==0
