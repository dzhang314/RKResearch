"""Fourth number alias: eliminate full degree-60 fiber via K0(1)."""
from fractions import Fraction
from flint import nmod_poly
import sympy as S
import argparse
from pathlib import Path
from runpy import run_path
A=argparse.ArgumentParser()
A.add_argument('--prime',type=int,default=103)
A.add_argument('--factor',type=int)
A.add_argument('--anchor',type=Path,default=Path(__file__).with_name('alias_b_anchor.py'))
A.add_argument('--projection',type=Path,default=Path(__file__).resolve().parent.parent/'dirk11-thirteen-invisible-pointwise-zero-z1-foreign-first-amplitude'/'project.py')
args=A.parse_args()
if args.factor is None:args.factor={103:0,227:0}[args.prime]

proj=run_path(str(args.projection))
du,dm,ds2,ds1,ds0=[proj[t] for t in ["ell","mu","s2","s1","s0"]]
F0,F1,Amp=[proj[t] for t in ["F0","F1","amp"]]
ell0,ell1=[S.Poly(F,du,domain=S.QQ[dm,ds2,ds1,ds0]) for F in [F0,F1]]
assert ell0.degree()==3 and ell1.degree()==6
anchor=run_path(str(args.anchor))
X,z,a,pa,pb,rr=[anchor[k] for k in ['X','z','a','P','Q','rr']]
df=rr.factor_list()[1]
assert [(h.degree(),n) for h,n in df]==[(1,52),(4,2),(4,20),(60,1)]
D=next(f.monic() for f,n in df if f.degree()==60)
assert D.is_irreducible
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

def run(prime,fi):
    assert S.isprime(prime) and prime>11
    def rr(t):
        t=S.Rational(t)
        return int(t.p)*pow(int(t.q),-1,prime)%prime
    def nmp(t):
        if not isinstance(t,S.Poly):t=S.Poly(t,z,domain=S.QQ)
        return nmod_poly([rr(t.nth(i)) for i in range(t.degree()+1)] if not t.is_zero else [],prime)
    full=nmp(D); assert full.degree()==60 and full[60]==1
    fact=sorted((h for h,n in full.factor()[1]),key=lambda q:(q.degree(),list(map(int,q.coeffs()))))
    mod=fact[fi]
    assert mod.factor()[1]==[(mod,1)] and mod.degree()=={(103,0):3,(227,0):1}[(prime,fi)]
    print('tested base place',prime,fi,mod.degree(),flush=True)
    class Base:
        def __init__(self,t):
            if isinstance(t,Base):self.n=t.n
            elif isinstance(t,nmod_poly):self.n=t%mod
            else:
                f=Fraction(t)
                self.n=nmod_poly([f.numerator*pow(f.denominator,-1,prime)%prime],prime)
        def __add__(self,t):return Base(self.n+Base(t).n)
        __radd__=__add__
        def __neg__(self):return Base(-self.n)
        def __sub__(self,t):return self+-Base(t)
        def __rsub__(self,t):return Base(t)+-self
        def __mul__(self,t):return Base(self.n*Base(t).n)
        __rmul__=__mul__
        def __pow__(self,k):
            aa=Base(1);p=self
            while k:
                if k&1:aa*=p
                p*=p;k//=2
            return aa
        def __eq__(self,t):return self.n==Base(t).n
        def inv(self):
            gg,v,w=self.n.xgcd(mod)
            assert gg==1
            x=Base(v); assert self*x==1
            return x
        def __truediv__(self,t):return self*Base(t).inv()
        def __rtruediv__(self,t):return Base(t)*self.inv()
    Z=Base(nmod_poly([0,1],prime)); Z.inv()
    def ev(cs,t,cast):
        a=cast(0)
        for v in reversed(cs):a=a*t+cast(v)
        return a
    def cf(P):
        q=S.Poly(P.as_expr(),a,domain=S.QQ[z])
        return [Base(nmp(q.nth(i))) for i in range(q.degree()+1)]
    qc=cf(pb)
    q0=[x/qc[-1] for x in qc]; assert len(q0)==5
    A4=Ext(q0[:4],Base)
    ar=ev(cf(pa),A4.gen(),A4.c).v
    # Q4, XQ4 and the degree<=3 anchor remainder with 3 shifts.
    models=[(i,q0) for i in range(2)]+[(i,ar) for i in range(3)]
    def arow(i):
        return [[f[k-j] if 0<=k-j<len(f) else Base(0) for k in [5,4,3,2,i]] for j,f in models]
    a0=-det(arow(0))/det(arow(1))
    a0.inv(); (a0-1).inv(); (Z*a0-1).inv()
    assert ev(q0,a0,Base)==0 and ev(ar,a0,Base)==0
    s2=q0[3]+a0; s1=q0[2]+a0*s2; s0=q0[1]+a0*s1
    assert q0[0]==-a0*s0
    Q=Base
    s0.inv()
    def cp(f,k,var,vals):
        h=S.Poly(f,*var,domain=S.QQ)
        return sum(k(co)*mul([v**i for v,i in zip(vals,powers)],k) for powers,co in h.terms())
    def mul(ys,k):
        q=k(1)
        for y in ys:q*=y
        return q
    ap=S.Poly(Amp,dm,domain=S.QQ[ds2,ds1,ds0])
    aa=[cp(ap.nth(i),Q,[ds2,ds1,ds0],[s2,s1,s0]) for i in range(4)]
    aa[-1].inv()
    AmpF=Ext([j/aa[-1] for j in aa[:-1]],Q); E=AmpF.c; mm=AmpF.gen()
    mm.inv(); a0=E(a0)
    Sh=[E(s0),E(s1),E(s2),E(1)]
    def rho(v):return cp(v,E,[dm,ds2,ds1,ds0],[mm,Sh[2],Sh[1],Sh[0]])
    slope=-rho(R1.nth(0))/rho(R1.nth(1))
    slope.inv()
    l0=E(1)/4-slope; l0.inv()
    q=mm/slope; q.inv()
    assert rho(ell0.as_expr().subs(du,0))==rho(ell0.nth(0))
    p0=l0*(Sh[1]*mm-(E(1)/2-slope)*Sh[0])/mm**2
    u0=l0*Sh[0]/mm
    def P(t):return t*(t*t+t*p0+u0)
    def IP(t):return t**4/4+t**3*p0/3+t*t*u0/2
    def IIP(t):return t**5/20+t**4*p0/12+t**3*u0/6
    def M(t):return t**6/6+t**5*p0/5+t**4*u0/4
    def So(t,k):return ev(Sh,t,k)
    def IR0(t,k):return sum(k(Sh[i])*t**(i+2)/(i+2) for i in range(4))
    def J(t,k):return sum(k(Sh[i])*t**(i+3)/(i+3) for i in range(4))
    def Hc(t,k):
        zz=k(E(Z))*t
        return t*(42*zz**4-84*zz**3+56*zz**2-14*zz+1)
    def B(t,k):return k(slope)*(t-k(q))
    Old=Ext(Sh[:3],E); k=Old.c; t=Old.gen(); po=P(t); po.inv()
    bB=(IP(t)/po).v
    assert bB==[-mm,slope,E(0)]
    cC=(IIP(t)/po).v
    K0=(-IR0(t,k)/po).v
    def C(t,k):return ev(cC,t,k)
    def K(t,k):return ev(K0,t,k)
    assert C(q,E)==0 and K(q,E)==0
    K1=K(E(1),E)
    K1.inv()
    print('Fourth-numeric alias impossible at this D60 place; all driver roots kept.',flush=True)
if __name__=='__main__':
    run(args.prime,args.factor)
