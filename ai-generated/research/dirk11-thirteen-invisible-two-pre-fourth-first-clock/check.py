"""Exact good-place unit proof of the literal first reverse weighted seed."""
from fractions import Fraction
from pathlib import Path
from runpy import run_path
from flint import nmod_poly, fmpq_poly, fmpq
import sympy as S
import argparse, traceback
parser=argparse.ArgumentParser()
default=Path(__file__).resolve().parent
parser.add_argument("--candidate",type=Path,default=default.parent/"dirk11-thirteen-invisible-two-pre-fourth-expanded-anchor"/"regular-physical.txt")
parser.add_argument("--projection",type=Path,default=default.parent/"dirk11-thirteen-invisible-pointwise-zero-z1-foreign-first-amplitude"/"project.py")
parser.add_argument("--prime",type=int,nargs="+",default=[103,127,227,1009,1013,1019])
parser.add_argument("--factor",type=int,nargs="+")
parser.add_argument("--max-residue-degree",type=int,default=24)
parser.add_argument("--place-index",type=int)
parser.add_argument("--regular-verified",action="store_true")
parser.add_argument("--exceptionals-verified",action="store_true")
parser.add_argument("--inspect-failure",action="store_true")
args=parser.parse_args()

Pj=run_path(str(args.projection))
du,dm,ds2,ds1,ds0=(Pj[t] for t in ("ell","mu","s2","s1","s0"))
F0,F1,AMP=(Pj[t] for t in ("F0","F1","amp"))
C=S.QQ[dm,ds2,ds1,ds0]
F0,F1=(S.Poly(f,du,domain=C) for f in (F0,F1))
assert [F0.degree(),F1.degree()]==[3,6]
Q2,T2=F1.pdiv(F0)
T2p,R2=T2.primitive()
assert T2.degree()==2 and F0.LC()**4*F1==Q2*F0+T2 and S.expand(T2p-dm**2*ds0**6/4608)==0
Q1,T1=F0.pdiv(R2)
T1p,R1=T1.primitive()
assert T1.degree()==1 and S.Poly(R2.LC()**2,du,domain=C)*F0==Q1*R2+T1 and S.expand(T1p-dm**2*ds0)==0
AP=S.Poly(AMP,dm,domain=S.QQ[ds2,ds1,ds0]); assert AP.degree()==3
X,Z=S.symbols("X Z")
j4=lambda t:42*t**4-84*t**3+56*t**2-14*t+1
j5=lambda t:(2*t-1)*(66*t**4-132*t**3+84*t**2-18*t+1)
HH,HHR=S.div(j5(Z*X)*j4(Z)-j4(Z*X)*j5(Z),X-1,X); assert HHR==0
HH=S.Poly(HH,X)
assert S.expand(HH.LC()-132*Z**5*j4(Z))==0
def det(M):
    if not M:return 1
    return sum((-1)**j*x*det([[z for k,z in enumerate(row) if k!=j] for row in M[1:]]) for j,x in enumerate(M[0]))
def adj(M):
    n=len(M)
    return [[(-1)**(i+j)*det([[z for l,z in enumerate(row) if l!=i] for k,row in enumerate(M) if k!=j]) for j in range(n)] for i in range(n)]
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def Ext(conf,Base,tag):
    """Quotient by a monic polynomial; no irreducibility assumed."""
    n=len(conf)
    class T:
        def __init__(self,v):assert len(v)==n; self.v=v
        @staticmethod
        def c(u):
            return u if isinstance(u,T) else T([Base(u)] + [Base(0)]*(n-1))
        @staticmethod
        def gen():return T.c(-conf[0]) if n==1 else T([Base(0),Base(1)]+[Base(0)]*(n-2))
        def __add__(self,b):return T([u+v for u,v in zip(self.v,T.c(b).v)])
        __radd__=__add__
        def __neg__(self):return T([-v for v in self.v])
        def __sub__(self,b):return self+-T.c(b)
        def __rsub__(self,b):return T.c(b)+-self
        def __mul__(self,b):
            arr=[Base(0)]*(2*n-1)
            for i,u in enumerate(self.v):
                for j,v in enumerate(T.c(b).v):arr[i+j]+=u*v
            for i in range(2*n-2,n-1,-1):
                for j in range(n):arr[i-n+j]-=arr[i]*conf[j]
            return T(arr[:n])
        __rmul__=__mul__
        def __pow__(self,k):
            assert k>=0
            out=T.c(1);t=self
            while k:
                if k&1:out*=t
                t*=t;k//=2
            return out
        def __eq__(self,b):return self.v==T.c(b).v
        def __bool__(self):return any(x!=0 for x in self.v)
        def mat(self):return list(zip(*[(self*T.gen()**j).v for j in range(n)]))
        def norm(self):return det(self.mat())
        def inv(self):
            mat=self.mat(); aa=[(-1)**j*det([[v for k,v in enumerate(row) if k!=j] for row in mat[1:]]) for j in range(n)]
            try:dinv=dot(mat[0],aa).inv()
            except (ZeroDivisionError,AssertionError) as exc:raise ZeroDivisionError(tag) from exc
            out=T([v*dinv for v in aa]); assert self*out==1
            return out
        def __truediv__(self,b):return self*T.c(b).inv()
        def __rtruediv__(self,b):return T.c(b)*self.inv()
        def flat(self):
            return [x for v in self.v for x in (v.flat() if hasattr(v,"flat") else [v])]
    return T
def ev(co,t,C):
    out=C(0)
    for x in reversed(co):out=out*t+C(x)
    return out
def evpoly(poly,C,vars,vals):
    P=S.Poly(poly,*vars,domain=S.QQ)
    if not P:return C(0)
    pows=[[v**i for i in range(P.degree(x)+1)] for x,v in zip(vars,vals)]
    sm=C(0)
    for ds,co in P.terms():
        pr=C(co)
        for i,d in enumerate(ds):pr*=pows[i][d]
        sm+=pr
    return sm
def run(prime,mod):
    class K:
        def __init__(self,t):
            if isinstance(t,K):self.n=t.n
            elif isinstance(t,nmod_poly):self.n=t%mod
            else:
                f=Fraction(t);self.n=nmod_poly([f.numerator*pow(f.denominator,-1,prime)%prime],prime)
        def __add__(self,t):return K(self.n+K(t).n)
        __radd__=__add__
        def __neg__(self):return K(-self.n)
        def __sub__(self,t):return self+-K(t)
        def __rsub__(self,t):return K(t)+-self
        def __mul__(self,t):return K(self.n*K(t).n)
        __rmul__=__mul__
        def __pow__(self,i):
            assert i>=0
            u=K(1);x=self
            while i:
                if i&1:u*=x
                x*=x;i//=2
            return u
        def __eq__(self,t):return self.n==K(t).n
        def inv(self):
            gg,c,d=self.n.xgcd(mod)
            if gg!=1:raise ZeroDivisionError("base")
            out=K(c);assert self*out==1;return out
        def __truediv__(self,t):return self*K(t).inv()
        def __rtruediv__(self,t):return K(t)*self.inv()
    z=K(nmod_poly([0,1],prime))
    def rat(poly):return evpoly(poly,K,[Z],[z])
    h=[rat(HH.nth(i)) for i in range(5)]
    Of=Ext([x/h[-1] for x in h[:4]],K,"ordinary a");O=Of.c;a=Of.gen()
    hh=[v/h[-1] for v in h]
    s2=O(hh[3])+a;s1=O(hh[2])+a*s2;s0=O(hh[1])+a*s1
    assert O(hh[0])+a*s0==0
    S0=[s0,s1,s2,O(1)]
    ac=[evpoly(AP.nth(i),O,[ds2,ds1,ds0],[s2,s1,s0]) for i in range(4)]
    Muf=Ext([u/ac[-1] for u in ac[:-1]],O,"amplitude mu");F=Muf.c;mu=Muf.gen()
    r1=[evpoly(R1.nth(i),F,[dm,ds2,ds1,ds0],[mu,F(s2),F(s1),F(s0)]) for i in range(2)]
    el=-r1[0]/r1[1]
    la=F(1)/4-el
    p=la*(F(s1)*mu-(F(1)/2-el)*F(s0))/mu**2
    u=la*F(s0)/mu
    SF=[F(v) for v in S0]
    OldF=Ext(SF[:3],F,"old S remainder");R=OldF.c;y=OldF.gen()
    old=(R(5)*y*y/6+R(p)*y+R(u)).norm()
    Nold=old.norm().norm()
    print('first-old absolute norm residue coefficients',list(map(int,Nold.n.coeffs())),flush=True)
    return list(map(int,Nold.n.coeffs()))

full=fmpq_poly([fmpq(x) for x in args.candidate.read_text().splitlines()])
fs=sorted((f/f.leading_coefficient() for f,e in full.factor()[1]),key=lambda f:(f.degree(),tuple(map(str,f.coeffs()))))
from hashlib import sha256
def reduced(f,prime):
    assert S.isprime(prime) and prime>11
    mm=nmod_poly([int(c.numerator)*pow(int(c.denominator),-1,prime) for c in f.coeffs()],prime)
    assert mm.degree()==f.degree() and mm.leading_coefficient()==1
    return mm

if args.regular_verified or args.exceptionals_verified:
    expected = {
        0:(103,[92,1],[64]),
        1:(127,[5,1],[54]),
        2:(103,[98,87,100,1],[16,31,102]),
    }
    message = 'all three regular factors excluded'
    if args.exceptionals_verified:
        assert not args.regular_verified
        assert full.degree()==292 and [f.degree() for f in fs]==[12,12,24,36,40,48,60,60]
        expected = {
            2:(103,[29,1],[100]),
            3:(103,[100,101,54,16,1],[93,73,75,98]),
            4:(103,[56,1],[89]),
            5:(103,[2,1],[76]),
            6:(103,[2,1],[76]),
        }
        message = 'five selected exceptional factors excluded (indices 0,1,7 are not covered)'
    else:
        assert full.degree()==144 and [f.degree() for f in fs]==[24,60,60]
    for fi,(prime,c,norm) in expected.items():
        f=fs[fi];mm=reduced(f,prime);mod=nmod_poly(c,prime)
        assert mod in [g for g,e in mm.factor()[1]]
        print('candidate',fi,'degree',f.degree(),'prime',prime,'place',c,flush=True)
        assert run(prime,mod)==norm
    print('VERIFIED:',message)
else:
    selected=range(len(fs)) if args.factor is None else args.factor
    for fi in selected:
        f=fs[fi]
        print('factor coefficient SHA256',fi,sha256((chr(10).join(map(str,f.coeffs()))+chr(10)).encode()).hexdigest(),flush=True)
        tested=False
        for prime in args.prime:
            try:mm=reduced(f,prime)
            except ValueError:continue
            for place,(mod,e) in enumerate(sorted(mm.factor()[1],key=lambda t:(t[0].degree(),list(map(int,t[0].coeffs()))))):
                if args.place_index is not None and place!=args.place_index:continue
                if mod.degree()>args.max_residue_degree:continue
                print('candidate',fi,'degree',f.degree(),'prime',prime,'place',list(map(int,mod.coeffs())),'multiplicity',e,flush=True)
                try:tested=run(prime,mod)
                except (ZeroDivisionError,ValueError) as exc:
                    print('bad residue',exc,flush=True)
                    if args.inspect_failure:traceback.print_exc()
                    tested=False
                if tested:break
            if tested:break
        print('RESULT',fi,'EXCLUDED' if tested else 'UNRESOLVED',flush=True)
