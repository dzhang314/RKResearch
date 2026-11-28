"""Monic first-clock projection without amplitude or slope-cofactor inverses."""
from fractions import Fraction
from pathlib import Path
from runpy import run_path
from flint import nmod_poly, fmpq_poly, fmpq
import sympy as S
import argparse, traceback
parser=argparse.ArgumentParser()
default=Path(__file__).resolve().parent
parser.add_argument("--candidate",type=Path,default=default.parent/"dirk11-thirteen-invisible-two-pre-fourth-expanded-anchor"/"exceptional-physical.txt")
parser.add_argument("--prime",type=int,nargs="+",default=[103,127,227,1009,1013,1019])
parser.add_argument("--factor",type=int,nargs="+")
parser.add_argument("--max-residue-degree",type=int,default=24)
parser.add_argument("--place-index",type=int)
parser.add_argument("--verified",action="store_true")
parser.add_argument("--inspect-failure",action="store_true")
args=parser.parse_args()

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
# Actual first proper clock j, then scale it to 1.  The upper algebra
# therefore records all a choices and every possible physical first j.
dm,ds2,ds0=S.symbols("p s2 s0")
L=1+ds2-dm
D=S.Rational(4,3)*dm+1-ds2/4
M=(1+dm)*L-D
Qp=S.Poly(M*(-S.Rational(5,6)-dm)-(L/4+D)*ds0,dm,domain=S.QQ[ds2,ds0])
assert Qp.degree()==3 and Qp.LC()==1
assert S.expand(D.subs(dm,1+ds2)-(13*ds2+28)/12)==0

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
    Jf=Ext(S0[:3],O,"actual first old clock"); J=Jf.c; j=Jf.gen()
    jinv=j.inv()
    S2=J(s2)*jinv;S1=J(s1)*jinv**2;S0new=J(s0)*jinv**3
    assert 1+S2+S1+S0new==0
    lost=(13*S2+28).norm().norm()
    print('ordinary lost-L norm residue',list(map(int,lost.n.coeffs())),flush=True)
    if lost==0:return False
    qc=[evpoly(Qp.nth(i),J,[ds2,ds0],[S2,S0new]) for i in range(3)]
    PF=Ext(qc,J,"monic first-clock p");P=PF.c;p=PF.gen()
    U=-P(5)/6-p
    LL=1+P(S2)-p
    DD=4*p/3+1-P(S2)/4
    MM=(1+p)*LL-DD
    assert MM*U-(LL/4+DD)*P(S0new)==0
    Old=Ext([P(S0new),P(S1),P(S2)],P,"old normalized hull")
    W=Old.c; x=Old.gen()
    v=x*x+W(p)*x+W(U)
    b=-W(DD)*x-W(MM)
    integral=x**4/20+W(p)*x**3/12+W(U)*x*x/6
    cols=[(b*v).v,(x*b*v).v,integral.v]
    fun=det(list(zip(*cols)))
    NN=fun.norm().norm().norm()
    print('first-clock C(q) absolute norm residue',list(map(int,NN.n.coeffs())),flush=True)
    return list(map(int,lost.n.coeffs())),list(map(int,NN.n.coeffs()))

full=fmpq_poly([fmpq(x) for x in args.candidate.read_text().splitlines()])
fs=sorted((f/f.leading_coefficient() for f,e in full.factor()[1]),key=lambda f:(f.degree(),tuple(map(str,f.coeffs()))))
from hashlib import sha256
def reduced(f,prime):
    assert S.isprime(prime) and prime>11
    mm=nmod_poly([int(c.numerator)*pow(int(c.denominator),-1,prime) for c in f.coeffs()],prime)
    assert mm.degree()==f.degree() and mm.leading_coefficient()==1
    return mm

if args.verified:
    assert full.degree()==292 and [f.degree() for f in fs]==[12,12,24,36,40,48,60,60]
    tests=[
        (0,127,[84,1],[19],[53]),
        (1,103,[50,90,73,40,1],[57,76,62,61],[61,28,81,34]),
        (7,103,[42,1],[88],[74]),
    ]
    for fi,prime,coeff,original,norm in tests:
        f=fs[fi];mm=reduced(f,prime);mod=nmod_poly(coeff,prime)
        assert mod in [g for g,e in mm.factor()[1]]
        print('candidate',fi,'degree',f.degree(),'prime',prime,'place',coeff,flush=True)
        assert run(prime,mod)==(original,norm)
    print('VERIFIED: all three remaining exceptional factors excluded')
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
                try:tested=bool(run(prime,mod))
                except (ZeroDivisionError,ValueError) as exc:
                    print('bad residue',exc,flush=True)
                    if args.inspect_failure:traceback.print_exc()
                    tested=False
                if tested:break
            if tested:break
        print('RESULT',fi,'EXCLUDED' if tested else 'UNRESOLVED',flush=True)
