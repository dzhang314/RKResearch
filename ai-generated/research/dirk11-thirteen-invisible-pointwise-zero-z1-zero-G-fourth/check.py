"""Exact characteristic-zero unit certificate via degree-stable reduction.
Requires the sibling degree-24 projection, SymPy, and python-flint.
The monic clock, old-root, and quadratic fifth-parameter bases are kept in full.
"""
import argparse
from runpy import run_path
from pathlib import Path
import sympy as S
from fractions import Fraction
from flint import nmod_poly
p0=argparse.ArgumentParser()
p0.add_argument('--projection',type=Path,default=Path(__file__).resolve().parent.parent/'dirk11-thirteen-invisible-pointwise-zero-z1-no-early-finite'/'project.py')
p0.add_argument('--prime',type=int,default=103)
args=p0.parse_args()
src=run_path(str(args.projection))
X,z,u,H,J4,J5=[src[t] for t in ['X','z','u','H','J4','J5']]
D=src['D2']
aa,bb=src['a'],src['b']
for n in [2,1]:
    aq,br=aa.pdiv(bb)
    assert br.degree()==n
    assert bb.LC()**(aa.degree()-bb.degree()+1)*aa==aq*bb+br
    cc,br=br.primitive()
    assert S.Poly(cc,z,domain=S.QQ).gcd(D).is_one
    aa,bb=bb,br
n0,n1=(S.Poly(bb.nth(i),z,domain=S.QQ).rem(D) for i in range(2))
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

def run(p):
    assert S.isprime(p) and p>11
    def rr(t):
        t=S.Rational(t)
        return int(t.p)*pow(int(t.q),-1,p)%p
    def nmp(t):
        if not isinstance(t,S.Poly):t=S.Poly(t,z,domain=S.QQ)
        return nmod_poly([rr(t.nth(i)) for i in range(t.degree()+1)] if not t.is_zero else [],p)
    mod=nmp(D)
    assert mod.degree()==24 and mod[24]==1
    class E:
        def __init__(self,t):
            if isinstance(t,E):self.q=t.q
            elif isinstance(t,nmod_poly):self.q=t%mod
            else:
                t=Fraction(t)
                self.q=nmod_poly([t.numerator*pow(t.denominator,-1,p)%p],p)
        def __add__(self,t):return E(self.q+E(t).q)
        __radd__=__add__
        def __neg__(self):return E(-self.q)
        def __sub__(self,t):return self+-E(t)
        def __rsub__(self,t):return E(t)+-self
        def __mul__(self,t):return E(self.q*E(t).q)
        __rmul__=__mul__
        def __pow__(self,k):
            aa=E(1);bb=self
            while k:
                if k%2:aa*=bb
                bb*=bb;k//=2
            return aa
        def __eq__(self,t):return self.q==E(t).q
        def inv(self):
            gg,g0,g1=self.q.xgcd(mod)
            assert gg==1, 'nonunit degree '+str(gg.degree())
            v=E(g0)
            assert self*v==1
            return v
        def __truediv__(self,t):return self*E(t).inv()
        def __rtruediv__(self,t):return E(t)*self.inv()
    def pea(t):return E(nmp(t))
    def ev(cs,t,cast):
        a=cast(0)
        for v in reversed(cs):a=a*t+cast(v)
        return a
    print(f'Exact monic clock and chronological residue checks at {p}.',flush=True)
    Z=E(nmod_poly([0,1],p))
    v0=-pea(n0)/pea(n1)
    coeff=[pea(S.Poly(H,X).nth(j))/pea(S.Poly(H,X).nth(4)) for j in range(5)]
    endpoint=Z.inv()
    def P(t):return t*t*t-(6*t*t)/5+3*t/10
    def IP(t):return t*t*(t-1)*(5*t-3)/20
    def IIP(t):return t*t*t*(t-1)**2/20
    A=v0
    s2=coeff[3]+A; s1=coeff[2]+A*s2; s0=coeff[1]+A*s1
    Sx=[s0,s1,s2, E(1)]
    assert coeff[0]==-A*s0
    assert E(1)/5+s2/4+s1/3+s0/2==0
    Old=Ext(Sx[:3],E); t=Old.gen()
    ps=P(t); ps.inv(); (t-1).inv(); t.inv(); (t-A).inv()
    bb=(IP(t)/ps).v
    cc=(IIP(t)/ps).v
    assert bb[2]==0
    def B(t,k):return ev(bb,t,k)
    def C(t,k):return ev(cc,t,k)
    def Q(t,k):return ev(Sx,t,k)
    def F(t,k):return C(t,k)*(B(t,k)+t-1)-(t-1)*B(t,k)**2
    for nm,r in [('terminal',E(0)),('anchor',E(1)),('fifth',A),('origin',endpoint)]:
        F(r,E).inv()
    F(t,Old.c).inv()
    print('All ordinary candidates excluded for first ghost before the fifth.')
    # Quadratic from immediate weighted fifth and compensated grade-six test.
    aa=A; aa.inv(); (aa-1).inv(); Q(aa,E).inv()
    Ba=B(aa,E); Ca=C(aa,E); Ua=P(aa); Ia=IP(aa); Ja=IIP(aa)
    (Ba*Ja-Ca*Ia).inv()
    a0=Ja*(Ia+(aa-1)*Ua)-(aa-1)*Ia**2
    a1=-Ja*(Ba+aa-1)-Ca*(Ia+(aa-1)*Ua)+2*(aa-1)*Ba*Ia
    a2=Ca*(Ba+aa-1)-(aa-1)*Ba**2
    a0.inv(); a2.inv()
    assert a0==3*aa**4*(aa-1)**4/400
    ga=[a0/a2,a1/a2]
    # E5 at b nonzero, so C(XV) = eta S(X)G; exact IR0(b)=0 already known.
    J=E(1)/6+s2/5+s1/4+s0/3
    J.inv()
    def check(r,k,Ty,nm):
        AA=k(aa); RR=k(r); b0=B(RR,k); c0=C(RR,k)
        gstar=Ty.gen()
        U=gstar-k(Ua); gg=gstar*k(Ba)-k(Ia); jj=gstar*k(Ca)-k(Ja)
        tt=(RR-1)*gg+(1-AA)*U*b0
        nn=(RR-1)*gg*b0+(1-AA)*U*c0-gg*c0
        # Relative multiplication norms across both the gamma and old-root algebras.
        tau=((1-RR)*nn**2*gg**2+(AA-1)*((RR-AA)*tt*gg-nn*gg-tt*jj)*(c0*tt-nn*b0)*U)*k(Q(aa,E))*gstar
        tau-=(1-AA)*jj**2*U*Q(RR,k)*tt**2
        def norm(a):
            ans=a.norm()
            return ans.norm() if k!=TE else ans
        norm(gg).inv(); norm(tt).inv(); norm(tau).inv()
        print(nm+': full fifth-parameter tower has unit cleared crossing, and live slope and tap leader.')
    Gm=Ext(ga,E)
    TE=Gm.c
    # All algebra is embedded in the chosen tower. To avoid type ambiguity,
    # compute with variables already cast to the highest algebra.
    for nm,r in [('old',None),('fifth',A),('origin',endpoint),('anchor',E(1)),('terminal',E(0))]:
        if nm=='old':
            Go=Ext([Old.c(q) for q in ga],Old.c)
            k=lambda w:Go.c(Old.c(w))
            check(t,k,Go,nm)
        else:
            check(r,TE,Gm,nm)

run(args.prime)
